#!/bin/sh
# ゲインと証明書を計算し、../Data.lean と ../RobustData.lean を作り直す
# 必要なもの: python3, numpy, scipy, sympy
set -e
cd "$(dirname "$0")"
python3 design.py    # 運動方程式の導出、線形化、LQR とカルマンゲイン
python3 cert.py      # ゲインを整数に丸め、証明書を探す
python3 genlean.py   # Data.lean を書き出す
python3 ctrbgen.py   # 可制御性・可観測性の行列を Data.lean に追加
python3 robgen.py    # RobustData.lean を書き出す
