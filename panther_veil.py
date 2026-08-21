"""panther_veil -- Veil/Lean 4 Network-centric Compositional Testing tester plugin."""

from pathlib import Path
from typing import Any, Dict, List, Tuple, Union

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
    """Service manager stub for the Veil (Lean 4) NCT tester.

    The command generation, deployment, and output analysis bodies are
    placeholders; they are implemented once the Lean tester binary exists.
    """

    OUTPUT_DIR = "panther_veil"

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

    def _do_prepare(self, plugin_manager=None):
        """Prepare the service before deployment.

        Args:
            plugin_manager: Plugin manager instance (optional).

        Returns:
            ``None`` -- the stub has nothing to prepare.
        """
        return None

    def generate_pre_compile_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run before compilation.

        Returns:
            An empty list.
        """
        return []

    def generate_compile_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the compilation commands.

        Returns:
            An empty list.
        """
        return []

    def generate_post_compile_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run after compilation.

        Returns:
            An empty list.
        """
        return []

    def generate_pre_run_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run before the tester starts.

        Returns:
            An empty list.
        """
        return []

    def generate_post_run_commands(self) -> List[Union[str, ShellCommand]]:
        """Build the commands run after the tester exits.

        Returns:
            An empty list.
        """
        return []

    def get_output_patterns(self) -> List[Tuple[str, str]]:
        """List the artifacts the tester writes inside the container.

        Returns:
            A list of ``(output_name, container_path)`` pairs.
        """
        return [
            ("trace_json", f"{self.OUTPUT_DIR}/trace.json"),
            ("metrics_json", f"{self.OUTPUT_DIR}/metrics.json"),
            ("tester_log", f"{self.OUTPUT_DIR}/tester.log"),
        ]

    def generate_run_command(self) -> Dict[str, Any]:
        """Build the tester's run command.

        Returns:
            A run-command mapping with an empty binary and argument list.
        """
        return {
            "working_dir": "/opt/panther_veil",
            "command_binary": "",
            "command_args": [],
            "timeout": 120,
            "command_env": {},
        }

    def generate_deployment_commands(self) -> str:
        """Build the deployment command rendered into the compose service.

        Returns:
            An empty string.
        """
        return ""

    def _do_run_tests(self) -> Dict[str, Any]:
        """Run the tester.

        Returns:
            The test results mapping.
        """
        return self.get_test_results()

    def set_collected_outputs(self, outputs: Dict[str, Any]) -> None:
        """Store the outputs collected from the execution environments.

        Args:
            outputs: Mapping of output type to the collected artifacts.
        """
        self._collected_outputs = outputs

    def analyze_outputs(self) -> Dict[str, Any]:
        """Analyze the collected outputs.

        Returns:
            A verdict mapping reporting that the tester has not run.
        """
        return {"passed": False, "success": False, "verdict": "not_run"}

    def get_test_results(self) -> Dict[str, Any]:
        """Return the final test results.

        Returns:
            The stored analysis results, or a not-run placeholder.
        """
        return self.final_analysis_res or {"success": False, "errors": ["not run"]}
