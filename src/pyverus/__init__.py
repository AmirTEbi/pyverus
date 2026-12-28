from .runtime import STUBS as _STUBS, ContractError, proof, spec, trusted, verify

globals().update(_STUBS)
__all__ = ["verify", "spec", "proof", "trusted", *_STUBS]
__version__ = "0.5.0"  # the only place where the version is set
