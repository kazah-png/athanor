"""Provider-independent AI integration for ATHANOR.

Hard rule: nothing in this module can verify or alter a mathematical claim.
Model output is a *proposal source* only. Any Lean artifact produced with the
help of a model must still pass the four acceptance conditions in
``rust/orchestrator/src/lean.rs`` (token scan, compilation, axiom report,
policy).

If no provider is configured, :class:`NullProvider` is used and the pipeline
runs on deterministic local strategies. Credentials are read from environment
variables and are never written to disk or logs.
"""

from __future__ import annotations

import json
import os
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Dict, List, Optional, Protocol


def _now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


@dataclass
class Capabilities:
    conjecture_generation: bool = False
    proof_suggestion: bool = False
    lemma_discovery: bool = False
    error_analysis: bool = False
    report_drafting: bool = False


@dataclass
class ModelConfig:
    base_url: Optional[str] = None
    model: Optional[str] = None
    api_key_env: str = "ATHANOR_AI_API_KEY"
    timeout_seconds: float = 60.0
    max_retries: int = 2
    capabilities: Capabilities = field(default_factory=Capabilities)

    @classmethod
    def from_env(cls) -> "ModelConfig":
        return cls(
            base_url=os.environ.get("ATHANOR_AI_BASE_URL"),
            model=os.environ.get("ATHANOR_AI_MODEL"),
            api_key_env=os.environ.get("ATHANOR_AI_KEY_ENV", "ATHANOR_AI_API_KEY"),
        )

    @property
    def configured(self) -> bool:
        return bool(self.base_url and self.model)


class Provider(Protocol):
    name: str

    def complete(self, prompt: str, system: Optional[str] = None) -> str:
        ...


class NullProvider:
    """Deterministic fallback: refuses to invent anything."""

    name = "null"

    def complete(self, prompt: str, system: Optional[str] = None) -> str:
        return (
            "No AI provider is configured. ATHANOR continues with deterministic "
            "strategies; this response contains no mathematical claim."
        )


def describe(config: Optional[ModelConfig] = None) -> Dict:
    config = config or ModelConfig.from_env()
    return {
        "configured": config.configured,
        "model": config.model,
        "base_url_configured": bool(config.base_url),
        "key_present": bool(os.environ.get(config.api_key_env)),
        "capabilities": config.capabilities.__dict__,
        "verification_role": "none - proposals only",
    }


class OpenAICompatibleProvider:
    """Minimal chat-completions adapter (no third-party dependencies)."""

    name = "openai-compatible"

    def __init__(self, config: ModelConfig, log_path: Path):
        self.config = config
        self.log_path = log_path
        self.log_path.parent.mkdir(parents=True, exist_ok=True)

    def _key(self) -> Optional[str]:
        return os.environ.get(self.config.api_key_env)

    def _log(self, record: Dict) -> None:
        record["at"] = _now()
        with self.log_path.open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(record, ensure_ascii=False) + "\n")

    def complete(self, prompt: str, system: Optional[str] = None) -> str:
        if not self.config.configured:
            raise RuntimeError("provider is not configured")
        messages: List[Dict[str, str]] = []
        if system:
            messages.append({"role": "system", "content": system})
        messages.append({"role": "user", "content": prompt})
        payload = json.dumps(
            {"model": self.config.model, "messages": messages, "temperature": 0}
        ).encode("utf-8")
        headers = {"Content-Type": "application/json"}
        key = self._key()
        if key:
            headers["Authorization"] = f"Bearer {key}"
        url = self.config.base_url.rstrip("/") + "/chat/completions"

        last_error: Optional[str] = None
        for attempt in range(self.config.max_retries + 1):
            started = time.time()
            try:
                request = urllib.request.Request(
                    url, data=payload, headers=headers, method="POST"
                )
                with urllib.request.urlopen(
                    request, timeout=self.config.timeout_seconds
                ) as response:
                    body = json.loads(response.read().decode("utf-8"))
                text = body["choices"][0]["message"]["content"]
                self._log(
                    {
                        "event": "completion",
                        "prompt_chars": len(prompt),
                        "response_chars": len(text),
                        "duration_ms": int((time.time() - started) * 1000),
                        "attempt": attempt,
                        "model": self.config.model,
                        "trusted_as_proof": False,
                    }
                )
                return text
            except (urllib.error.URLError, KeyError, json.JSONDecodeError) as exc:
                last_error = f"{type(exc).__name__}: {exc}"
                self._log(
                    {
                        "event": "error",
                        "attempt": attempt,
                        "error": last_error,
                        "trusted_as_proof": False,
                    }
                )
                time.sleep(min(2 ** attempt, 8))
        raise RuntimeError(f"model request failed: {last_error}")


def build_provider(
    config: Optional[ModelConfig] = None, log_dir: Optional[Path] = None
) -> Provider:
    config = config or ModelConfig.from_env()
    if not config.configured:
        return NullProvider()
    return OpenAICompatibleProvider(
        config, (log_dir or Path("artifacts/ai")) / "requests.jsonl"
    )


if __name__ == "__main__":
    print(json.dumps(describe(), indent=2))
    print(build_provider().complete("ping"))
