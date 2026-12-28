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

# 質量とモータの力に誤差がある場合（cvxpy が必要）
# python adaptive_cert.py   # AdaptiveData.lean を作り直す
# python adaptive_mpc.py    # 先読みの長さと、計画が見つかる最大の傾き
# python adaptive_sim.py --corners
# OUT=figs python adaptive_figs.py

# オブザーバ編のセンサ構成の比較と図 8（200 回のシミュレーション）
# python observer_checks.py 200 fig08.png
