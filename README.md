# 二重倒立振子の安定性を Lean 4 で証明する

Zenn の記事のコードです。

- [1万回テストしても「倒れない」は証明できない](https://zenn.dev/koukoui/articles/lean-double-pendulum)
- [速度がわからなくても「倒れない」は証明できるのか？](https://zenn.dev/koukoui/articles/lean-double-pendulum-observer)
- [重さも力も正確にわからないロボットは、学びながら立てるのか](https://zenn.dev/koukoui/articles/lean-double-pendulum-adaptive)
- [ぶら下がった振子は、自分で立ち上がれるのか](https://zenn.dev/koukoui/articles/lean-double-pendulum-swing-up)
- [証明済みの振子が、ある日倒れた](https://zenn.dev/koukoui/articles/lean-double-pendulum-relearn)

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
- `Hjb.lean`：HJB 方程式の検証定理、LQR は特別な場合
- `Energy.lean`：振り上げに必要な仕事（制御の方法によらない）
- `RegionData.lean`：受け止める範囲の証明書（自動生成）
- `Region.lean`：非線形モデルのまま、LQR が必ず受け止める範囲
- `Handoff.lean`：振り上げから LQR への切り替え
- `DamperData.lean`：ヒンジに抵抗が加わったときの証明書（自動生成）
- `Damper.lean`：抵抗のある振子のモデル、必要な仕事、第 4 回の保証が崩れること、作り直した保証
- `Relearn.lean`：失敗のデータで候補を消す規則と、2 つの検査による引き継ぎ
- `Picture.lean`：画像 1 枚だけから力を決める制御器では、直立を安定にできないこと（非線形モデル）
- `Sampled.lean`：1 コマの間、力を固定する場合は、直立から離れていく成分が必ず残ること（線形モデル）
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

## 記事の定理との対応：振り上げと受け止め

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（HJB の検証） | `hjb_lower`、`hjb_attained`、`hjb_optimal` | `Hjb.lean` |
| 定理 2（LQR は特別な場合） | `lqr_hjb` | `Hjb.lean` |
| 定理 3（必要な仕事） | `swingup_work`、`swingup_travel` | `Energy.lean` |
| 定理 4（受け止める範囲） | `catch_region`、`catch_upright`、`same_tilt_mem`、`any_tilt_mem` | `Region.lean` |
| 定理 5（切り替え） | `safe_handoff` | `Handoff.lean` |
| 定理 6（推定値での切り替え） | `handoff_by_estimate` | `Handoff.lean` |

範囲の証明書は `search/region_cert.py` で探し、`search/region_gen.py` で `RegionData.lean` にします。振り上げの計算と図は `swingup.py`、`swingup_figs.py` です（追加で `casadi` が必要）。振り上げが成功することは、シミュレーションで確かめただけです。

## 記事の定理との対応：抵抗の変化と学び直し

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（5 個の比） | `eom_iff_ratios` | `Damper.lean` |
| 定理 2（古い保証は使えない） | `old_guarantee_breaks` | `Damper.lean` |
| 定理 3（奪われる仕事） | `swingup_work`、`lost_nonneg` | `Damper.lean` |
| 定理 4（3 つの収支） | `balance_cart`、`balance_lower`、`balance_upper` | `Relearn.lean` |
| 定理 5（本当の値は消えない） | `Row.true_kept`、`balances_linear`、`remaining_antitone` | `Relearn.lean` |
| 定理 6（作り直した保証） | `new_catch`、`new_upright`、`same_tilt_mem`、`any_tilt_mem` | `Damper.lean` |
| 定理 7（引き継ぎは失敗しない） | `safe_relearn` | `Relearn.lean` |

証明書は `search/damper_cert.py`、`search/damper_gen.py` で作ります。全体のシミュレーションは `relearn_demo.py`、`relearn_stats.py`、図は `damper_figs.py` です（先に `swingup.py` を実行）。測定値から係数の区間を求める計算は Python で書いたもので、区間が本当の値を含むことは証明していません。

## 記事の定理との対応：画像 1 枚の限界

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（画像 1 枚では、直立を安定にできない） | `one_picture_never_approaches`、`no_approach`、`onePictureLoop_reversible` | `Picture.lean` |
| 定理 2（1 コマの間、力を固定すると、必ず離れていく） | `one_picture_sampled_grows`、`step_reverse`、`det_Ah`、`trace_Ah` | `Sampled.lean` |

どちらも、ヒンジに抵抗がない場合の定理です。世界モデルの学習と実験は `search/world_model/` にあります。世界モデルや、学習した制御器の正しさは証明していません。

## 証明の範囲

証明しているのは、摩擦・遅延・入力の上限・センサの故障を含まない**モデル**の性質です。実機の安全を保証するものではありません。`Region.lean`、`Handoff.lean`、`Picture.lean` は、入力を連続的に変える非線形モデルについての定理です。`Sampled.lean` は、入力を 1 コマずつ固定する線形モデルについての定理です。それ以外の非線形モデルの安定性は直立点の近くに限り、台車の移動範囲とモータの力のずれは線形モデルについての定理です。`Adaptive` で始まるファイルと `Tube.lean` は、20 ミリ秒ごとに制御する離散時間の線形モデルについての定理で、センサの雑音は含みません。
