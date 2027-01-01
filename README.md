# BoyerMooreStringSearch

[![Lean Action CI](https://github.com/rikitoro/BoyerMooreStringSearch/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/rikitoro/BoyerMooreStringSearch/actions/workflows/lean_action_ci.yml)

Boyer–Moore 文字列探索の正しさと文字比較回数を Lean 4 と CSLib で検証する。

- 第3段階まで完了。比較の基準となる素朴探索について、最左の一致位置を返すことと文字比較回数の上界を証明した。
- 第4段階に着手。不一致文字規則だけを使う簡略版に向けて、まず1か所を右から照合する関数を実装し、テストした。

## 探索の仕様

本文 `T` とパターン `P` は `Array Char` で表す。位置は0始まりで、`Char` 単位で数える。
`naiveSearch T P` の型は `TimeM Nat (Option Nat)`。

- `.ret` は最左の一致位置 `some s`。一致がなければ `none`、空パターンなら `some 0` を返す。
- `.time` は探索中に `eqCost` で本文とパターンの文字を比較した回数。一致・不一致とも1回と数え、同じ本文位置を再度比較すればその分も加算する。前処理、添字演算、表引きは含めない。

## 素朴探索で証明したこと

| 定理 | 内容 |
|---|---|
| `eqCost_ret`、`eqCost_time` | 文字の等値判定は正しく、比較回数は1回 |
| `SearchSpec.unique` | 同じ入力に対して探索仕様を満たす結果は一意 |
| `SearchInv.zero`、`SearchInv.step` | 「位置 `s` より前に一致がない」という不変条件の初期化と更新 |
| `matchLeft_correct` | 位置 `s` での照合に成功することと `MatchesAt T P s` が同値 |
| `naive_correct` | 最左の一致位置を返し、一致がない場合に限り `none` を返す |
| `naive_empty`、`naive_tooLong` | 空パターンと本文より長いパターンの結果、および比較回数が0であること |
| `matchLeft_time_le` | 1か所の照合は高々 `P.size` 回の比較で終わる |
| `naive_time_le` | 探索全体の文字比較回数は候補数とパターン長の積以下 |

```lean
theorem naive_time_le (T P : Array Char) :
  (naiveSearch T P).time ≤ (T.size + 1 - P.size) * P.size := by
  simpa [naiveSearch] using naiveAux_time_le T P 0 (T.size + 1 - P.size)
```

候補数は `T.size + 1 - P.size`。自然数の減算なので、パターンが本文より長い場合は0になる。
空パターンでは候補数は `T.size + 1` だが、パターン長が0なので上界も0になる。

| 本文 | パターン | 素朴探索の結果 | 比較回数 | 上界 |
|---|---|---|---:|---:|
| `AAB` | `AB` | `some 1` | 4 | 4 |
| `AAAAA` | `AAA` | `some 0` | 3 | 9 |
| `HERE IS A SIMPLE EXAMPLE` | `EXAMPLE` | `some 17` | 27 | 126 |
| `A` が20個 | `BAAAA` | `none` | 16 | 80 |
| `A` が20個 | `AAAAB` | `none` | 80 | 80 |
| `ABC` | 空 | `some 0` | 0 | 0 |
| `AB` | `ABC` | `none` | 0 | 0 |

`A` が20個の本文では、長さ5のパターンを置ける位置は16か所ある。左から照合すると、`BAAAA` は各位置で1回目、`AAAAB` は5回目に不一致となる。

## 第4段階　右からの照合と不一致文字規則

`matchRight T P s fits` は、パターン全体が本文に収まる位置 `s` で、パターンの末尾から先頭に向かって照合する。
`fits` は `s + P.size ≤ T.size` の証明。返り値の型は `TimeM Nat RightResult`。

- `.matched` は全文字の一致を表す。空パターンも0回の比較で一致する。
- `.mismatch j c` の `j` は右から見て最初に不一致となったパターン内の添字、`c` はその位置の本文文字 `T[s + j]`。

例えば `HERE IS A SIMPLE EXAMPLE` の位置9で `EXAMPLE` を照合すると、末尾の `MPLE` が一致し、次に本文の `I` とパターンの `A` が異なる。結果は `.mismatch 2 'I'`、比較回数は5回。

次に、照合結果の正しさと比較回数の上界を証明する。その後、文字 `c` のパターン内での最右位置から移動量を求め、飛ばす位置に一致がないことを示す。簡略版の探索全体では、最左一致、素朴探索との `.ret` の一致、文字比較回数の上界を証明する。

## ビルドとテスト

Lean と CSLib はともに v4.37.1。elan と Git が使える環境でリポジトリ直下から実行する。依存のリビジョンは `lake-manifest.json` に固定している。

```bash
lake build
lake env lean Playground.lean
lake env lean Tests/Naive.lean
lake env lean Tests/MatchRightTest.lean
```

- 既定のビルド対象は `BMSProofs`。`Playground.lean` では小例を `#eval` と `#guard` で確認する。
- 素朴探索は `A` と `B` からなる本文長0〜7、パターン長0〜5の全16,065組および固定例13件で、結果と比較回数を参照実装と照合する。
- 右からの照合は同じ範囲でパターンが収まる全48,213か所を検査する。左から全位置を調べて一番右の不一致を求め、返り値と比較回数を照合する。空パターンや日本語などの固定例も確認する。

### Comparator

Linux 上で bubblewrap が利用できる環境を使う。独立に検査する場合は、変更を反映したクリーンな作業コピーで実行する。

```bash
lake comparator --paranoid
```

検査対象は第3段階までの11定理。課題側の `sorry` は残し、証明側は課題側を import しない。

### Lean Beam による証明生成の試行

[使い方](beam_scripts/BeamSorry.md) に従い、別端末で `"$(lean --print-prefix)/bin/lean-beam" serve` を起動する。
課題をコピーすれば、既存の証明を残したまま試せる。

```bash
cp -n BMSChallenge.lean BeamPractice.lean
S=beam_scripts/beam_sorry.py
python3 -B "$S" BeamPractice.lean --list
python3 -B "$S" BeamPractice.lean --sorry 4 --prompt-file BMSModel/Spec.lean
```

新規コピー直後の4番は `SearchInv.zero`。上の例は送信内容の確認まで。`--live` を加えると OpenAI API を呼び出す。保存は `--write` を指定した場合のみ。保存後は `--list` で番号を再確認する。

## ファイル構成

| ファイル | 内容 |
|---|---|
| [BMSModel.lean](BMSModel.lean) | 課題と証明で共有する定義の入口 |
| [BMSModel/Cost.lean](BMSModel/Cost.lean) | 文字比較 `eqCost` |
| [BMSModel/Spec.lean](BMSModel/Spec.lean) | `MatchesAt`、`SearchInv`、`SearchSpec` |
| [BMSModel/Naive.lean](BMSModel/Naive.lean) | 左からの照合と素朴探索 |
| [BMSModel/MatchRight.lean](BMSModel/MatchRight.lean) | 右からの照合と不一致情報 |
| [BMSChallenge.lean](BMSChallenge.lean) | 検査する定理文 |
| [BMSProofs.lean](BMSProofs.lean) | 各定理の証明と補題 |
| [comparator.json](comparator.json) | 検査対象と許可公理 |
| [Playground.lean](Playground.lean) | 実行例 |
| [Tests/Naive.lean](Tests/Naive.lean)・[Tests/MatchRightTest.lean](Tests/MatchRightTest.lean) | 回帰テスト |
| [beam_scripts/](beam_scripts/) | Lean Beam と OpenAI API による証明生成の試行 |
