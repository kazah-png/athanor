"""ATHANOR Python integrations package.

This package never decides mathematical truth; it only provides optional,
provider-independent model access for proposals and analysis.
"""

from .provider import (  # noqa: F401
    Capabilities,
    ModelConfig,
    NullProvider,
    Provider,
    build_provider,
    describe,
)
