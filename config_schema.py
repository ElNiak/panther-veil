"""Configuration schema for the panther_veil (Veil / Lean 4 NCT) tester plugin."""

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

    version: str = Field(default="v0", description="Tester build identifier")
    commit: str = Field(default="", description="Git commit of the fork")


class PantherVeilConfig(ServiceConfig):
    """Service configuration for panther_veil.

    Fields mirror the CLI of the `panther_veil_<protocol>` tester binary.
    """

    implementation: ImplementationConfig = Field(
        default_factory=lambda: ImplementationConfig(
            name="panther_veil", type=ImplementationType.TESTERS
        )
    )
    protocol: ProtocolConfig = Field(
        default_factory=lambda: ProtocolConfig(
            name="minip",
            version="v0",
            role="client",
            target="ping_pong_server",
        )
    )
    test: str = Field(default="ping_server_test", description="Tester program")
    seed: int = Field(default=0, ge=0, description="PRNG + cvc5 seed")
    iterations: int = Field(default=100, ge=1, description="Counted events")
    timeout: int = Field(default=120, ge=1, description="Wall-clock seconds")
