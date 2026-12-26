# 二重倒立振子の安定性を Lean 4 で証明する

Zenn の記事のコードです。

- [1万回テストしても「倒れない」は証明できない](https://zenn.dev/koukoui/articles/lean-double-pendulum)
- [速度がわからなくても「倒れない」は証明できるのか？](https://zenn.dev/koukoui/articles/lean-double-pendulum-observer)
- [重さも力も正確にわからないロボットは、学びながら立てるのか](https://zenn.dev/koukoui/articles/lean-double-pendulum-adaptive)（公開準備中）

Lean 4.38.0-rc2 と、`lakefile.toml` で固定した Mathlib のコミットを使います。

```
lake exe cache get   # Mathlib のビルド済みファイルを取得
lake build           # 証明を検査し、使っている公理と参照経路を表示
```

- `Lyapunov.lean` / `Theory.lean`：リアプノフの直接法・間接法、LQR の最適性、カルマンゲイン
- `Separation.lean`：分離定理、可制御性・可観測性の双対性、PBH 判定
- `Data.lean` / `RobustData.lean`：モデル、整数に丸めたゲイン、証明書（自動生成）
- `Linear.lean`：線形モデルの安定性、可制御性・可観測性の検査
- `Safety.lean` / `Robust.lean`：台車の移動範囲、モータの力のずれ
- `Nonlinear.lean` / `Jacobian.lean`：非線形モデル、線形化の検証、局所安定性
- `Adaptive.lean`：質量とモータの力の誤差を 3 つの比にまとめる、分離の回復、安全な同定、範囲内のどの値でも縮むこと
- `Tube.lean`：安全な計画の継続、学習器の提案を検査する監督器、直立への復帰
- `AdaptiveMain.lean` / `AdaptiveExample.lean`：全体の定理と、±15 % の誤差がある具体例
- `AdaptiveBasic.lean` / `AdaptiveData.lean`：補題と、証明書（自動生成）
- `Check.lean`：公理の一覧、`Trace.lean`：参照経路をたどる `#path` コマンド
- `search/`：ゲインと証明書を探した Python（証明の正しさには関係しない）。`search/run.sh` で作り直せる

## 記事の定理との対応：重さと力に誤差がある場合

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（3 つの比） | `eom_iff_ratios`、`eom_scale` | `Adaptive.lean` |
| 定理 2（分離の回復） | `separation`、`Run.err_tendsto` | `Adaptive.lean`、`AdaptiveMain.lean` |
| 定理 3（安全な同定） | `true_mem_ident`、`ident_antitone` | `Adaptive.lean` |
| 定理 4（範囲内のどの値でも縮む） | `ratios_mem_box`、`robust_contract` | `Adaptive.lean` |
| 定理 5（安全な計画は途切れない） | `Valid.shift`、`Valid.mono` | `Tube.lean` |
| 定理 6（学習器によらない安全性） | `always_safe` | `Tube.lean` |
| 定理 7（補正の予算） | `within_budget`、`Supervised.upright` | `Tube.lean`、`AdaptiveMain.lean` |
| 定理 8（全体） | `uncertain_pendulum`、`actual_force_le`、`uncertain_pendulum_upright` | `AdaptiveExample.lean` |

記事の図と表は、`search/` の `adaptive_mpc.py`、`adaptive_sim.py`、`adaptive_figs.py` で作り直せます（`numpy`、`scipy`、`cvxpy`、`matplotlib`、日本語フォント Noto Sans CJK JP が必要）。ここで使う計画の検査は数値計算で、Lean の `Valid` を満たすことは証明していません。

## 証明の範囲

証明しているのは、摩擦・遅延・入力の上限・センサの故障を含まない**モデル**の性質です。実機の安全を保証するものではありません。非線形モデルの安定性は直立点の近くに限り、台車の移動範囲とモータの力のずれは線形モデルについての定理です。`Adaptive` で始まるファイルと `Tube.lean` は、20 ミリ秒ごとに制御する離散時間の線形モデルについての定理で、センサの雑音は含みません。
