"""panther_veil -- Veil/Lean 4 Network-centric Compositional Testing tester plugin."""

import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple, Union

from panther.config.core.models import ProtocolConfig
from panther.config.core.models.service import ServiceConfig
from panther.core.command_processor.models.shell_command import ShellCommand
from panther.core.docker_builder.plugin_mixin.service_manager_docker_mixin import (
    ServiceManagerDockerMixin,
)
from panther.core.exceptions.error_handler_mixin import ErrorHandlerMixin
from panther.plugins.core.plugin_decorators import register_plugin
from panther.plugins.core.structures.plugin_type import PluginType
from panther.plugins.services.testers.tester_event_mixin import TesterManagerEventMixin
from panther.plugins.services.testers.tester_service_manager_mixin import (
    TesterServiceManagerMixin,
)


@register_plugin(
    plugin_type=PluginType.TESTER,
    name="panther_veil",
    version="0.1.0",
    description=(
        "Veil (Lean 4) NCT tester: SMT-sampled generation + executable-spec oracle"
    ),
    supported_protocols=["minip"],
    external_dependencies=["docker"],
)
class PantherVeilServiceManager(
    TesterServiceManagerMixin,
    ServiceManagerDockerMixin,
    TesterManagerEventMixin,
    ErrorHandlerMixin,
):
    """Service manager for the Veil (Lean 4) NCT tester.

    Drives the ``panther_veil_minip`` binary baked into the tester image, plants
    the coordination marker the IUT waits on, and turns the tester's
    ``trace.json`` into a PANTHER verdict.
    """

    OUTPUT_DIR = "panther_veil"
    WORKING_DIR = "/opt/panther_veil"
    BINARY = "/opt/panther_veil/panther_veil_minip"

    def __init__(
        self,
        service_config_to_test: ServiceConfig,
        service_type: Any,
        protocol: ProtocolConfig,
        implementation_name: str,
        event_manager=None,
        global_config=None,
        test_case=None,
        **kwargs,
    ):
        """Initialize the panther_veil service manager.

        Args:
            service_config_to_test: Veil service configuration.
            service_type: Type of service (should be 'TESTERS').
            protocol: Protocol configuration object.
            implementation_name: Name of the implementation.
            event_manager: Event manager instance (optional).
            global_config: Global configuration dictionary (optional).
            test_case: Parent test case, for execution environment access.
            **kwargs: Additional arguments forwarded to the base initializer.
        """
        super().__init__(
            service_config_to_test,
            service_type,
            protocol,
            implementation_name,
            event_manager,
            global_config=global_config,
            test_case=test_case,
            **kwargs,
        )
        self.standard_tester_initialization(
            service_config_to_test,
            service_type,
            protocol,
            implementation_name,
            event_manager,
            include_protocol_in_template=True,
            plugin_dir=Path(__file__).parent,
        )
        self.final_analysis_res: Dict[str, Any] = {}
        self._collected_outputs: Dict[str, Any] = {}

    def handle_event(self, event) -> None:
        """Handle an event addressed to this service manager.

        Declared abstract further up the chain, so the class cannot be
        instantiated without it. There is no Veil-specific handling yet; the
        mixin chain does the work.

        Args:
            event: The event to handle.
        """
        self.logger.debug(
            "panther_veil handling event: %s", type(event).__name__
        )
        parent = super()
        if hasattr(parent, "handle_event"):
            parent.handle_event(event)

    def _do_prepare(self, plugin_manager=None):
        """Prepare the service before deployment.

        Args:
            plugin_manager: Plugin manager instance (optional).

        Returns:
            ``None`` -- the tester binary ships in the image, so there is
            nothing to prepare on the host.
        """
        return None

    def _ports(self) -> Tuple[int, int]:
        """Resolve the ports this tester targets and binds.

        Returns:
            A ``(server_port, client_port)`` pair from the version YAML, falling
            back to the minip defaults.
        """
        version = getattr(self.service_config_to_test, "version", None)
        client = dict(getattr(version, "client", None) or {})
        return (
            client.get("target", {}).get("port", 4443),
            client.get("network", {}).get("port", 4997),
        )

    def generate_pre_compile_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run before compilation.

        Returns:
            An empty list -- the binary is already built into the image.
        """
        return []

    def generate_compile_commands(self) -> List[Union[str, ShellCommand]]:
        """Signal readiness so the IUT stops waiting on this tester.

        Core blocks every non-tester service for up to 300 s on a ``*ivy*_ready``
        marker and then exits 1, so the name must contain ``ivy`` even though this
        tester is not Ivy.

        Returns:
            One shell command writing the coordination marker.
        """
        marker = f"/app/coordination/{self.service_name}_ivy_ready"
        return [f'mkdir -p /app/coordination && echo "ready_$(date +%s)" > {marker}']

    def generate_post_compile_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run after compilation.

        Returns:
            An empty list.
        """
        return []

    def generate_pre_run_commands(self) -> List[Union[str, ShellCommand]]:
        """Create the directory the tester writes its artifacts into.

        Returns:
            One ``mkdir`` command.
        """
        return [f"mkdir -p /app/logs/{self.OUTPUT_DIR}"]

    def generate_post_run_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run after the tester exits.

        Returns:
            An empty list.
        """
        return []

    def get_output_patterns(self) -> List[Tuple[str, str]]:
        """List the artifacts the tester writes inside the container.

        Returns:
            ``(output_name, path)`` pairs relative to the service's log directory.
        """
        return [
            ("trace_json", f"{self.OUTPUT_DIR}/trace.json"),
            ("metrics_json", f"{self.OUTPUT_DIR}/metrics.json"),
            ("tester_log", f"{self.OUTPUT_DIR}/tester.log"),
            ("runtime_stdout", "runtime/stdout.log"),
            ("runtime_stderr", "runtime/stderr.log"),
            ("coordination_log", "coordination.log"),
        ]

    def generate_deployment_commands(self) -> str:
        """Build the tester's argument string.

        Peer addresses stay as ``$(resolve_hostname ...)`` substitutions because
        PANTHER resolves service names only inside the container, from the
        generated entrypoint.

        Returns:
            The space-joined argument string.
        """
        server_port, client_port = self._ports()
        cfg = self.service_config_to_test
        target = self.service_targets or "ping_pong_server"
        return " ".join(
            [
                f"--seed {cfg.seed}",
                f"--iterations {cfg.iterations}",
                f"--server $(resolve_hostname {target} dotted):{server_port}",
                f"--client $(resolve_hostname {self.service_name} dotted):{client_port}",
                f"--timeout-ms {cfg.timeout * 1000}",
                f"--log-dir /app/logs/{self.OUTPUT_DIR}",
            ]
        )

    def generate_run_command(self) -> Dict[str, Any]:
        """Build the tester's run command.

        Returns:
            A run-command mapping consumed by ``CommandProcessor``. The timeout
            exceeds the tester's own deadline so the harness never kills a run
            that is about to write its verdict.
        """
        return {
            "working_dir": self.WORKING_DIR,
            "command_binary": self.BINARY,
            "command_args": self.generate_deployment_commands(),
            "timeout": self.service_config_to_test.timeout + 30,
            "command_env": {},
        }

    def _do_run_tests(self) -> Dict[str, Any]:
        """Run the tester.

        Returns:
            The test results mapping.
        """
        return self.get_test_results()

    def _trace_document(self) -> Optional[Dict[str, Any]]:
        """Locate and parse the collected ``trace.json``.

        Collected outputs arrive keyed by output name and service, each value a
        mapping from environment name to an absolute path.

        Returns:
            The parsed trace document, or ``None`` if no trace was collected.

        Raises:
            OSError: The trace path exists but cannot be read.
            ValueError: The trace content is not valid JSON.
        """
        for key, value in self._collected_outputs.items():
            if not key.startswith("trace_json"):
                continue
            if isinstance(value, dict):
                value = next(iter(value.values()), None)
            if not isinstance(value, str):
                continue
            path = Path(value)
            return json.loads(path.read_text() if path.is_file() else value)
        return None

    def _verdict(self, verdict, doc=None, errors=None) -> Dict[str, Any]:
        """Shape one verdict into the mapping core expects.

        Args:
            verdict: The verdict tag, from ``trace.json`` or a failure of our own.
            doc: The parsed trace document, when there is one.
            errors: Explicit error list; derived from the verdict when omitted.

        Returns:
            A result mapping whose ``passed`` key decides PASS/FAIL.
        """
        doc = doc or {}
        passed = verdict == "pass"
        return {
            "passed": passed,
            "success": passed,
            "verdict": verdict,
            "exit_code": doc.get("exit_code"),
            "reason": doc.get("reason", ""),
            "seed": doc.get("seed"),
            "iterations_done": doc.get("iterations_done"),
            "errors": (
                errors
                if errors is not None
                else ([] if passed else [f"{verdict}: {doc.get('reason', '')}"])
            ),
            "analysis_summary": (
                f"panther_veil verdict={verdict} exit_code={doc.get('exit_code')} "
                f"iterations={doc.get('iterations_done')}"
            ),
        }

    def analyze_outputs(self) -> Dict[str, Any]:
        """Turn the collected trace into a PANTHER verdict.

        Returns:
            The result mapping; a missing or unreadable trace fails the run rather
            than passing it by default.
        """
        try:
            doc = self._trace_document()
        except (OSError, ValueError) as exc:
            return self._verdict("unreadable_trace", errors=[str(exc)])
        if doc is None:
            return self._verdict("missing_trace", errors=["trace.json not collected"])
        return self._verdict(doc.get("verdict", "unknown"), doc)

    def set_collected_outputs(self, outputs: Dict[str, Any]) -> None:
        """Store collected outputs and analyse them immediately.

        Args:
            outputs: Mapping of output type to collected artifacts.
        """
        self._collected_outputs = outputs if isinstance(outputs, dict) else {}
        analysis = self.analyze_outputs()
        self.final_analysis_res = {
            "success": analysis["passed"],
            "passed": analysis["passed"],
            "test_name": self.get_test_name(),
            "role": str(self.role),
            "outputs": self._collected_outputs,
            "analysis": analysis,
            "errors": analysis["errors"],
        }

    def get_test_results(self) -> Dict[str, Any]:
        """Return the final test results.

        Returns:
            The stored analysis, or a not-run placeholder.
        """
        return self.final_analysis_res or {
            "success": False,
            "passed": False,
            "errors": ["not run"],
        }
