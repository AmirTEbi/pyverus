from .runtime import STUBS as _STUBS, ContractError, proof, rule, spec, tested, trusted, verify

globals().update(_STUBS)
__all__ = ["verify", "spec", "proof", "trusted", "tested", "rule", *_STUBS]
__version__ = "0.8.0"  # the only place where the version is set
