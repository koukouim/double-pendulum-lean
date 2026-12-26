# 二重倒立振子の安定性を Lean 4 で証明する

Zenn の記事のコードです。

- [1万回テストしても「倒れない」は証明できない](https://zenn.dev/koukoui/articles/lean-double-pendulum)
- [速度がわからなくても「倒れない」は証明できるのか？](https://zenn.dev/koukoui/articles/lean-double-pendulum-observer)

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
- `Check.lean`：公理の一覧、`Trace.lean`：参照経路をたどる `#path` コマンド
- `search/`：ゲインと証明書を探した Python（証明の正しさには関係しない）。`search/run.sh` で作り直せる

## 証明の範囲

証明しているのは、摩擦・遅延・入力の上限・センサの故障を含まない**モデル**の性質です。実機の安全を保証するものではありません。非線形モデルの安定性は直立点の近くに限り、台車の移動範囲とモータの力のずれは線形モデルについての定理です。
