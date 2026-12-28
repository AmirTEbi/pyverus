from .runtime import STUBS as _STUBS, proof, spec, trusted, verify

globals().update(_STUBS)
__all__ = ["verify", "spec", "proof", "trusted", *_STUBS]
__version__ = "0.1.0"
