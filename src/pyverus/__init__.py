from .runtime import STUBS as _STUBS, ContractError, proof, spec, tested, trusted, verify

globals().update(_STUBS)
__all__ = ["verify", "spec", "proof", "trusted", "tested", *_STUBS]
__version__ = "0.7.0"  # the only place where the version is set
