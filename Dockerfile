# =============================================================================
# panther_veil (NCT-in-Lean 4) tester -- plain Dockerfile.
#
# This is the BuildKit-free twin of Dockerfile.buildkit. Keep both: the builder
# computes `plugin_dir / "Dockerfile"` (service_manager_docker_mixin.py:394) and
# validates that path exists (docker_builder.py:1793) BEFORE preferring the
# buildkit variant (docker_builder.py:1068). Deleting this file fails service
# preparation even though the buildkit file is the one actually built.
#
# Differences from Dockerfile.buildkit, all forced by the absence of BuildKit:
# no `# syntax=` directive and no `RUN --mount=type=cache`. Because the buildkit
# variant caches /opt/panther_veil/.lake across builds, it also has to do the
# restore, build and staging in a single RUN -- a cache mount is invisible to a
# later layer. This file cannot cache, so it keeps the readable multi-RUN form
# and the manifest-first split, which is its only source of reuse. The apt
# package sets must stay identical; a unit test enforces that.
# =============================================================================

ARG BUILDPLATFORM=linux/amd64
ARG TARGETPLATFORM=linux/amd64
ARG TARGETOS=linux
ARG TARGETARCH=amd64
ARG BUILDVARIANT

ARG RUNTIME_MODE=minimal
ARG BASE_IMAGE=panther_base_service:latest

ARG VERSION=master
ARG DEPENDENCIES="[]"

# =============================================================================
# STAGE 1: BUILD -- clang/libc++, Lean toolchain, Mathlib cache, the executable
# =============================================================================
FROM --platform=$TARGETPLATFORM ${BASE_IMAGE} AS build

ARG TARGETARCH
ARG TARGETPLATFORM
ARG BUILDPLATFORM
ENV DEBIAN_FRONTEND=noninteractive

# lean-cvc5 compiles its FFI with the clang driver and forces -stdlib=libc++
# (.lake/packages/cvc5/lakefile.lean:89,96). The fork's CI pins the 15 series;
# focal's own clang-12 is the fallback if apt.llvm.org drops the channel.
# unzip is not optional: lean-cvc5 fetches cvc5-Linux-x86_64-static.zip and shells
# out to `unzip` by name, and panther_base_service does not ship it.
RUN apt-get update && \
    apt-get install --no-install-recommends -y ca-certificates curl gnupg unzip && \
    ( curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key \
        -o /etc/apt/trusted.gpg.d/llvm.asc && \
      echo "deb http://apt.llvm.org/focal/ llvm-toolchain-focal-15 main" \
        > /etc/apt/sources.list.d/llvm15.list && \
      apt-get update && \
      apt-get install --no-install-recommends -y \
        clang-15 lld-15 libc++-15-dev libc++abi-15-dev ) \
    || ( rm -f /etc/apt/sources.list.d/llvm15.list && apt-get update && \
         apt-get install --no-install-recommends -y \
           clang-12 lld-12 libc++-12-dev libc++abi-12-dev )
RUN CLANG="$(command -v clang-15 || command -v clang-12)" && \
    update-alternatives --install /usr/bin/cc    cc    "$CLANG" 100 && \
    update-alternatives --install /usr/bin/clang clang "$CLANG" 100

# --default-toolchain none: the version comes from lean-toolchain, never "stable".
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH

WORKDIR /opt/panther_veil

# Manifest first so the Mathlib restore is its own cached layer: a later Lean
# source edit re-runs only the Panther build, not the multi-GB cache fetch.
COPY lean-toolchain lakefile.lean lake-manifest.json ./
RUN (lake exe cache get || lake exe cache get)

COPY . .
# -R is mandatory: Lake stores -K options in the lakefile trace (lakefile.lean:94-96)
# and `cache get` above already configured the workspace.
RUN (lake build -R -KskipWidget=1 panther_veil_minip \
     || (rm -rf .lake/packages/cvc5 && lake build -R -KskipWidget=1 panther_veil_minip)) \
    && test -x .lake/build/bin/panther_veil_minip

# Stage the binary with every shared object except those glibc itself guarantees.
# Denylist, not allowlist: panther_base_service ships no gmp and Lean links GMP,
# so an allowlist keyed on libc++ would drop libgmp.so.10 and the binary would die
# at load. Both stages share one base and one glibc, so copying a library the base
# already has is harmless; missing one is not.
RUN mkdir -p /staging/lib && \
    cp .lake/build/bin/panther_veil_minip /staging/ && \
    ldd .lake/build/bin/panther_veil_minip \
      | awk '/=> \//{print $3}' \
      | grep -vE '/lib(c|m|dl|pthread|rt|gcc_s|resolv)\.so' \
      | xargs -r -I{} cp -L {} /staging/lib/

# =============================================================================
# STAGE 2: RUNTIME -- base image; tshark, tcpdump, iproute2, python3 inherited
# =============================================================================
FROM --platform=$TARGETPLATFORM ${BASE_IMAGE} AS runtime

ARG RUNTIME_MODE
ARG TARGETPLATFORM
ARG TARGETOS
ARG TARGETARCH
ARG VERSION

WORKDIR /opt/panther_veil
COPY --from=build /staging/panther_veil_minip ./panther_veil_minip
COPY --from=build /staging/lib/ ./lib/

# Set outright rather than prepended: panther_base_service defines no
# LD_LIBRARY_PATH, so appending ":$LD_LIBRARY_PATH" would leave a trailing empty
# entry, which the dynamic loader reads as the current working directory.
ENV LD_LIBRARY_PATH=/opt/panther_veil/lib

RUN mkdir -p /app/logs/panther_veil /app/coordination

LABEL runtime.mode="${RUNTIME_MODE}"
LABEL platform.os="${TARGETOS}"
LABEL platform.arch="${TARGETARCH}"
LABEL service.type="tester"
LABEL service.name="panther_veil"
LABEL version="${VERSION}"
LABEL runtime.description="PANTHER NCT-in-Lean 4 tester environment"

HEALTHCHECK --interval=30s --timeout=10s --start-period=5s --retries=3 \
    CMD /opt/panther_veil/panther_veil_minip --help >/dev/null || exit 1

# Matches panther_ivy's final stage: no custom ENTRYPOINT. The compose layer
# generates and mounts a per-service entrypoint script.
CMD ["/bin/bash"]
