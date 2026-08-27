"""Configuration schema for the panther_veil (Veil / Lean 4 NCT) tester plugin."""

from pathlib import Path
from typing import Any, ClassVar, Dict, Optional

from pydantic import Field

from panther.config.core.models.service import (
    ImplementationConfig,
    ImplementationType,
    ProtocolConfig,
    ServiceConfig,
    VersionBase,
)


class PantherVeilVersion(VersionBase):
    """Version information for a panther_veil tester build."""

    version: str = Field(default="functional", description="Protocol version this build targets")
    commit: str = Field(default="", description="Git commit of the fork")
    client: Dict[str, Any] = Field(
        default_factory=dict, description="Client-role ports"
    )
    server: Dict[str, Any] = Field(
        default_factory=dict, description="Server-role ports"
    )


class PantherVeilConfig(ServiceConfig):
    """Service configuration for panther_veil.

    Fields mirror the CLI of the `panther_veil_<protocol>` tester binary.
    """

    VERSION_CLASS: ClassVar[Optional[type]] = PantherVeilVersion

    implementation: ImplementationConfig = Field(
        default_factory=lambda: ImplementationConfig(
            name="panther_veil", type=ImplementationType.TESTERS
        )
    )
    protocol: ProtocolConfig = Field(
        default_factory=lambda: ProtocolConfig(
            name="minip",
            version="functional",
            role="client",
            target="ping_pong_server",
        )
    )
    version: Optional[PantherVeilVersion] = Field(
        default=None,
        description="Resolved version configuration, loaded from version_configs/<protocol>/",
    )
    test: str = Field(default="ping_server_test", description="Tester program")
    seed: int = Field(default=0, ge=0, description="PRNG + cvc5 seed")
    iterations: int = Field(default=100, ge=1, description="Counted events")
    timeout: int = Field(default=120, ge=1, description="Wall-clock seconds")

    @classmethod
    def load_version(
        cls,
        version_configs_dir: Optional[str] = None,
        version: Optional[str] = None,
        protocol_version_override: Optional[str] = None,
    ):
        """Resolve the version YAML inside its protocol subdirectory.

        Tester plugins store version configs as
        ``version_configs/<protocol>/<version>.yaml``, a layout the generic
        implementation does not search.

        Args:
            version_configs_dir: Explicit directory holding version YAML files.
            version: Specific version to load.
            protocol_version_override: Protocol version from the experiment config.

        Returns:
            A :class:`PantherVeilVersion` populated from the matching YAML file.
        """
        if version_configs_dir is None:
            effective_version = protocol_version_override or version
            if effective_version:
                matches = sorted(
                    (Path(__file__).parent / "version_configs").glob(
                        f"*/{effective_version}.yaml"
                    )
                )
                if matches:
                    version_configs_dir = str(matches[0].parent)
        return super().load_version(
            version_configs_dir, version, protocol_version_override
        )
