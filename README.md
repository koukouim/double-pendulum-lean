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
- `HjbStable.lean`：力に上限があるときの HJB の最小化、HJB の解によるリアプノフの安定性定理（線形化しない一般の定理）
- `HjbData.lean`：直立の近くの `V` の証明書（自動生成）
- `HjbRegion.lean`：検査に通る制御則なら必ず直立に近づくこと（`sin θ` のまま扱う）
- `Energy.lean`：振り上げに必要な仕事（制御の方法によらない）
- `RegionData.lean`：受け止める範囲の証明書（自動生成）
- `Region.lean`：非線形モデルのまま、LQR が必ず受け止める範囲
- `Handoff.lean`：LQR への切り替え
- `Damper.lean`：ヒンジに抵抗のある振子のモデル、効くのは 5 個の比だけであること、抵抗に奪われる仕事
- `RelearnData.lean`：抵抗と値の幅を見込んだ検査の証明書（自動生成）
- `RelearnRegion.lean`：抵抗があると古い検査が使えないこと、新しい検査に通る制御則なら必ず直立に近づくこと
- `Relearn.lean`：失敗のデータで候補を消す規則と、学び直したあとの保証
- `Picture.lean`：画像 1 枚だけから力を決める制御器では、直立を安定にできないこと（非線形モデル）
- `Learning.lean`：失敗から学ぶループは、有限回の失敗で終わること（失敗するたびに、予測と記録がはっきり食い違う場合）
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

## 証明の範囲

証明しているのは、摩擦・遅延・入力の上限・センサの故障を含まない**モデル**の性質です。実機の安全を保証するものではありません。`Region.lean`、`Handoff.lean`、`Picture.lean` は、入力を連続的に変える非線形モデルについての定理です。`Sampled.lean` は、入力を 1 コマずつ固定する線形モデルについての定理です。それ以外の非線形モデルの安定性は直立点の近くに限り、台車の移動範囲とモータの力のずれは線形モデルについての定理です。`Adaptive` で始まるファイルと `Tube.lean` は、20 ミリ秒ごとに制御する離散時間の線形モデルについての定理で、センサの雑音は含みません。

## 記事の定理との対応：HJB の 1 本の制御則による振り上げ

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（制御則は最善） | `hjbInput_min` | `HjbStable.lean` |
| 定理 2（安定性の一般論） | `hjb_lyapunov` | `HjbStable.lean` |
| 定理 3（検査に通れば直立に近づく） | `passes_upright`、`passes_reach`、`hjb_same_tilt`、`hjb_any_tilt` | `HjbRegion.lean` |
| 補題（検査に通る制御則がある） | `HjbCert.core`、`hjb_decrease`、`passes_uh` | `HjbData.lean`、`HjbRegion.lean` |

記事にない関連の定理：`uh` をつないだ場合の `hjb_upright`、コストの上限 `hjb_upright_cost`、逆算したコストに対する HJB の等式 `hjb_exact`。

記事の図と表は、`search/` の `hjb_cert.py`、`hjb_gen.py`、`hjb_swing.py`、`hjb_check.py`、`hjb_figs.py` で作り直せます（`casadi`、`cvxpy`、`matplotlib` が必要。`gcc` があると速くなります）。`hjb_char.py` が 1 本の制御則です（HJB の特性方程式を多重シューティングで解く）。`hjb_control.py` は、最初の初期値を探す非線形最適化です。ぶら下がった状態から範囲に届くことと、制御則が検査に通ることは数値計算で、Lean では証明していません。

## 記事の定理との対応：抵抗が加わった振子の学び直し

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（5 個の比） | `eom_iff_ratios` | `Damper.lean` |
| 定理 2（古い検査は使えない） | `old_check_fails`、`no_old_law`、`oldPasses_before` | `RelearnRegion.lean` |
| 定理 3（奪われる仕事） | `swingup_work`、`lost_nonneg` | `Damper.lean` |
| 定理 4（3 つの収支） | `balance_cart`、`balance_lower`、`balance_upper`、`balances_linear` | `Relearn.lean` |
| 定理 5（本当の値は消えない） | `Row.true_kept`、`remaining_antitone` | `Relearn.lean` |
| 定理 6（新しい検査） | `new_upright`、`new_same_tilt`、`new_any_tilt` | `RelearnRegion.lean` |
| 補題（どの候補でも通る制御則） | `Cert.core`、`passes_wn` | `RelearnData.lean`、`RelearnRegion.lean` |
| 定理 7（学び直したあとの保証） | `safe_relearn`、`exists_law` | `Relearn.lean` |

証明書は `search/relearn_cert.py 6`、`search/relearn_gen.py` で作ります。制御則は `hjb_par.py`（5 個の値を入力にした HJB の制御則）、学習は `relearn_learn.py`、全体のシミュレーションは `relearn_demo.py` と `relearn_stats.py`、検査のテストは `relearn_check.py`、収支の式の比較は `relearn_ident.py`、図は `relearn_figs.py` です。学び直しや振り上げが成功すること、作り直した制御則が検査に通ること、測定値から求めた区間が本当の値を含むことは、数値計算で、Lean では証明していません。

## 記事の定理との対応：画像 1 枚の限界

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（画像 1 枚では、直立を安定にできない） | `one_picture_never_approaches`、`no_approach`、`onePictureLoop_reversible` | `Picture.lean` |
| 定理 2（1 コマの間、力を固定すると、必ず離れていく） | `one_picture_sampled_grows`、`step_reverse`、`det_Ah`、`trace_Ah` | `Sampled.lean` |

どちらも、ヒンジに抵抗がない場合の定理です。世界モデルの学習と実験は `search/world_model/` にあります。世界モデルや、学習した制御器の正しさは証明していません。

## 記事の定理との対応：カメラと失敗から学ぶ

| 記事の定理 | Lean の定理 | ファイル |
|---|---|---|
| 定理 1（失敗は有限回で終わる） | `failures_bounded`、`failure_removes_ball`、`failures_separated`、`truth_kept`、`cand_nonempty` | `Learning.lean` |
| 定理 1 の補足 | `failures_le_boxes`、`exists_success` | `Learning.lean` |
| 定理 2（推定の精度は、目の精度で決まる） | `estimate_error` | `Learning.lean` |
| 検査を通した値は、残った候補に入る | `checked_mem` | `Learning.lean` |

実験は `search/camera/` にあります。定理の仮定（失敗すると、予測と映像がはっきり食い違う）は、実験で確かめたもので、証明していません。
