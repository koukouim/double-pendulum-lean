# 映像だけから学ぶ世界モデル（第 6 回の実験）

Lean の証明（`Picture.lean`、`Sampled.lean`）とは独立した、数値実験のコードです。証明の正しさには関係しません。実験用の試作で、整理されたライブラリではありません。

## 実行の順番

すべてこのフォルダの中で実行します。`run.sh` は、Python 3.12 と PyTorch をこのフォルダの中に用意します。2 番以降は `.venv/bin/python` で動かし、追加で `scipy`、`opencv-python`、`matplotlib`、`pillow` が必要です。

| 順番 | コマンド | 内容 |
|---|---|---|
| 1 | `bash run.sh` | 3 つの世界モデルの学習（GPU で 30 分、90 分、30 分）と評価 |
| 1b | `python train.py mix1_90 --minutes 90 --k 1 --c 32 --h 512 --batch 96 --near 0.5`、`python check.py mix1_90` | 画像 1 枚のモデルを、3 枚のモデル（`mix3`）と同じ 90 分学習し直す。図 3 と 4.3 節はこのモデルの結果 |
| 2 | `python loop.py near3 12 > loop.log` | 4.2 節：想像の中の練習と学び直し |
| 3 | `python loop.py mix3 14 > loop_mix3.log`、`python loop.py mix1_90 12 > loop_mix1_90.log` | 4.3 節：3 枚と 1 枚の比較（`mix3` は 11 周で止めた） |
| 4 | `python verify.py near3`、`python cmp.py`、`python where.py` | 新しい姿勢での検証 |
| 5 | `python swing.py mix3 16 80 1` | 5 章：振り上げ（近さを潜在空間で測る。改善が止まったので 13 周で止めた） |
| 6 | `python swing2.py mix3 20 80 2 0 swing_mix3_80.pt` | 近さを、画像の中の色ごとの中心位置で測る |
| 7 | `python diag.py` | 5.2 節：届いた姿勢を受け止められるか |
| 8 | `python swing3.py 16 swing2_mix3.pt` | 5.1 節：成否の予測を計画に入れると、予測の隙を突く（6 周で止めた） |
| 9 | `python swing4.py 20 swing2_mix3.pt swing4_a.pt 1 2` | 3 つの予測がそろって認める計画だけを使う（9 周で止めた） |
| 10 | `python final.py swing4_a.pt 24 24 5 9001` | 24 通りの出発点での検証 |
| 11 | `python figs.py` | 図（日本語フォント Noto Sans CJK JP が必要） |

## 主なファイル

- `pend.py`：振子のシミュレータと 64×64 画素のカメラ
- `model.py`、`train.py`：世界モデルと学習
- `check.py`：潜在状態からの読み出し、予測のずれ、制御の評価
- `loop.py`：想像の中の練習、実際の試行、予測の学び直しのくり返し

学習は時間で区切るので、計算機の速さによって結果は変わります。学習済みのモデルは含めていません。
