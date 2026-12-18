from functools import wraps
from typing import Callable, TypeVar

F = TypeVar("F", bound=Callable)


def requires(condition: str) -> Callable[[F], F]:
    """Attaches a formal Z3 precondition contract to a Python function."""

    def decorator(func: F) -> F:
        existing = getattr(func, "__axioma_requires__", [])
        func.__axioma_requires__ = [*existing, condition]  # type: ignore[attr-defined]

        @wraps(func)
        def wrapper(*args, **kwargs):
            return func(*args, **kwargs)

        wrapper.__axioma_requires__ = func.__axioma_requires__  # type: ignore[attr-defined]
        return wrapper  # type: ignore[return-value]

    return decorator


def ensures(condition: str) -> Callable[[F], F]:
    """Attaches a formal Z3 postcondition contract to a Python function."""

    def decorator(func: F) -> F:
        existing = getattr(func, "__axioma_contracts__", [])
        func.__axioma_contracts__ = [*existing, condition]  # type: ignore[attr-defined]

        @wraps(func)
        def wrapper(*args, **kwargs):
            return func(*args, **kwargs)

        wrapper.__axioma_contracts__ = func.__axioma_contracts__  # type: ignore[attr-defined]
        return wrapper  # type: ignore[return-value]

    return decorator
