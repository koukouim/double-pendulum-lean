#!/bin/bash
# 第6回（世界モデル）の学習と評価。止めても、もう一度実行すれば、終わったジョブの続きから始まる
# Python と PyTorch は、すべてこのフォルダの中に入る。フォルダを消せば元に戻る
set -e
cd "$(dirname "$0")"
export PYTORCH_ENABLE_MPS_FALLBACK=1
if [ ! -x .venv/bin/python ] || ! .venv/bin/python -c 'import torch, numpy' 2>/dev/null; then
  export UV_CACHE_DIR="$PWD/.tools/cache" UV_PYTHON_INSTALL_DIR="$PWD/.tools/python"
  UV=$(command -v uv || true)
  if [ -z "$UV" ]; then
    UV="$PWD/.tools/uv/bin/uv"
    if [ ! -x "$UV" ]; then
      echo "準備中：uv（Python の管理ツール）を入れています"
      python3 -m venv --clear .tools/uv && .tools/uv/bin/python -m pip install -q --disable-pip-version-check uv || { echo "uv を入れられませんでした。表示されたエラーを確認してください。"; exit 1; }
    fi
  fi
  echo "準備中：Python 3.12 と PyTorch を入れています（数分かかることがあります）"
  "$UV" venv --clear --managed-python --python 3.12 .venv
  "$UV" pip install --python .venv/bin/python torch numpy
fi
if command -v caffeinate >/dev/null; then exec caffeinate -i .venv/bin/python run.py "$@"; else exec .venv/bin/python run.py "$@"; fi
