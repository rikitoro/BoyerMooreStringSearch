# BoyerMooreStringSearch • 第1段階

本文とパターンから 1 文字ずつ取り出して比較する操作をモデル化する。返り値が変わっても比較回数は 1 になることを確かめる。

## 動かし方

Lean のバージョン管理ツール elan と Git が使える環境で、このディレクトリから実行する。初回は CSLib と Mathlib などの依存を取得する。

```bash
lean --version
lake update cslib
lake build BMSModel
lake env lean Playground.lean
```

想定する Lean は 4.37.1。出力には 3 個の型と、順に `(true, 1)`、`(false, 1)` が現れる。末尾の `#guard` は期待値の確認用。依存の解決に成功したら、生成された `lake-manifest.json` を Git 管理下に置く。

## 二つの定理

1. `BMSChallenge.lean` で、比較が true を返す条件と回数の定理を読む。ここには `sorry` を残す。
2. `BMSProofs.lean` に同じ名前の定理がある。まず `eqCost_ret`、次に `eqCost_time` の `sorry` を置き換える。最初の手がかりは `simp [eqCost]`。二つのファイルはそれぞれ `BMSModel` だけを import する。
3. 途中では `lake build BMSProofs` で未解決の箇所を確認できる。既定の `lake build` の対象も `BMSProofs`。

両方の証明を埋めてから、次の順に検査する。Linux の標準のサンドボックスでは bubblewrap と、それを実行できる環境が必要になる。

```bash
lake build BMSChallenge BMSProofs
lake comparator
lake comparator --paranoid
```

学習用の初期状態では両方の解答が `sorry` なので、comparator の検査に合格しない。許可公理に `sorryAx` を加えない。段階が進んだら課題と解答を章ごとに分割し、証明済みの範囲を独立に検査できるようにする。

## 確認範囲

CSLib [v4.37.1 の TimeM](https://github.com/leanprover/cslib/blob/v4.37.1/Cslib/Algorithms/Lean/TimeM.lean) を参考にしたひな形。作成環境に Lean / Lake がなく、ビルド・実行・comparator は未確認。依存を解決する前の構成なのでマニフェストは含まない。探索本体や前処理は後の段階で追加する。
