# source this first: keeps the interpreter and caches on /data, so compute nodes can use them
_root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export UV_PYTHON_INSTALL_DIR="$_root/.uv-python" UV_CACHE_DIR="$_root/.uv-cache"
[ -d "$_root/.venv" ] && export PATH="$_root/.venv/bin:$PATH"
unset _root
