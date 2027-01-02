# BoyerMooreStringSearch

[![Lean Action CI](https://github.com/rikitoro/BoyerMooreStringSearch/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/rikitoro/BoyerMooreStringSearch/actions/workflows/lean_action_ci.yml)

Lean 4 と CSLib を使って、Boyer–Moore 文字列探索の正しさと文字比較回数を検証する。

第4段階まで完了。不一致文字規則（bad character rule）だけを使う簡略版 BM と素朴探索について、任意の入力で最左の一致位置が等しいことと、両者の文字比較回数の上界を証明した。一致接尾辞規則（good suffix rule）は未実装。

## 探索の仕様

本文 `T` とパターン `P` は `Array Char` で表す。位置は0始まりで、`Char` 単位で数える。
`naiveSearch T P` と `badCharSearch T P` の返り値はいずれも `TimeM Nat (Option Nat)`。

- `.ret` は最左の一致位置 `some s`。一致がなければ `none`、空パターンなら `some 0` を返す。
- `.time` は探索中に `eqCost` で本文とパターンの文字を比較した回数。一致・不一致とも1回と数える。前処理、添字演算、表引きは含めない。

両方の探索が同じ仕様 `SearchSpec` を満たすことを示し、結果の一意性から等価性を導いた。

```lean
theorem badChar_eq_naive (T P : Array Char) :
  (badCharSearch T P).ret = (naiveSearch T P).ret := by
  exact SearchSpec.unique (badChar_correct T P) (naive_correct T P)
```

## 不一致文字規則

素朴探索は各候補で左から照合し、不一致なら1文字進む。簡略版 BM は右から照合し、不一致になった本文の文字を使って次の候補を決める。

1. `buildBadChar` でパターン中の各文字の最右の添字に1を足した値を表に登録する。未登録の文字は0として扱う。
2. 位置 `s` で `matchRight` が `.mismatch j c` を返したら、本文文字 `c` の表の値を `r` として、`max 1 (j + 1 - r)` だけ進む。
3. `badCharShift_safe` により、位置 `s` から次の候補の直前まで一致がないことが分かる。これを使って「現在位置より前に一致はない」という不変条件 `SearchInv` を保つ。

例えば `HERE IS A SIMPLE EXAMPLE` から `EXAMPLE` を探すと、調べる開始位置は 0 → 7 → 9 → 12 → 17。位置9では末尾の `MPLE` が一致した後、本文の `I` とパターンの `A` が異なる。`I` はパターンにないので、添字2での不一致から3文字進む。

## 文字比較回数

`naive_time_le` と `badChar_time_le` で、文字比較回数が「候補数 × パターン長」以下になることを証明した。

```lean
import BMSProofs
open BMS

example (T P : Array Char) :
    (naiveSearch T P).time ≤ (T.size + 1 - P.size) * P.size :=
  naive_time_le T P

example (T P : Array Char) :
    (badCharSearch T P).time ≤ (T.size + 1 - P.size) * P.size :=
  badChar_time_le T P
```

自然数の減算なので、パターンが本文より長い場合の候補数は0になる。空パターンでも比較回数は0になる。

簡略版 BM では、初期の `fuel` を候補数とし、1回の照合で高々 `P.size` 回比較する。移動量にかかわらず、再帰呼び出しごとに `fuel` は1減る。

| 本文 | パターン | 共通の結果 | 素朴探索 | 簡略版 BM | 上界 |
|---|---|---|---:|---:|---:|
| `HERE IS A SIMPLE EXAMPLE` | `EXAMPLE` | `some 17` | 27 | 15 | 126 |
| `XXABC` | `ABC` | `some 2` | 5 | 4 | 9 |
| `AAAAA` | `AAA` | `some 0` | 3 | 3 | 9 |
| `A` が20個 | `BAAAA` | `none` | 16 | 80 | 80 |
| `A` が20個 | `AAAAB` | `none` | 80 | 16 | 80 |
| `ABC` | 空 | `some 0` | 0 | 0 | 0 |
| `AB` | `ABC` | `none` | 0 | 0 | 0 |

`A` が20個の本文から `BAAAA` を探す場合、簡略版 BM は各位置で右から4文字が一致し、5文字目で失敗して1文字ずつ進む。16か所で5回ずつ比較するため、上界の80回に達する。比較回数の大小は入力によって逆転する。

## 証明した定理

| 対象 | 定理 |
|---|---|
| 比較の結果とコスト | `eqCost_ret`、`eqCost_time` |
| 仕様の一意性と探索の不変条件 | `SearchSpec.unique`、`SearchInv.zero`、`SearchInv.step` |
| 左からの照合と素朴探索 | `matchLeft_correct`、`naive_correct`、`naive_empty`、`naive_tooLong` |
| 素朴探索の比較回数 | `matchLeft_time_le`、`naive_time_le` |
| 右からの照合と比較回数 | `matchRight_correct`、`matchRight_mismatch`、`matchRight_time_eq`、`matchRight_time_le` |
| 最右出現位置表と移動量 | `buildBadChar_correct`、`buildBadChar_eq_zero_iff`、`badCharShift_bounds` |
| スキップの正しさ | `badCharShift_safe`、`SearchInv.badCharStep` |
| 簡略版 BM の正しさ、等価性、比較回数 | `badChar_correct`、`badChar_eq_naive`、`badChar_time_le` |

## ビルドとテスト

Lean と CSLib はともに v4.37.1。elan と Git が使える環境でリポジトリ直下から実行する。

```bash
lake build
lake env lean Playground.lean
lake env lean Tests/Naive.lean
lake env lean Tests/MatchRightTest.lean
lake env lean Tests/BadCharSearchTest.lean
```

`A` と `B` からなる本文長0〜7、パターン長0〜5の全16,065組を使う。

- 素朴探索は固定例13件も含めて、結果と比較回数を参照実装と照合する。
- 右からの照合はパターンが収まる全48,213か所で、照合結果と比較回数を検査する。
- 簡略版 BM は素朴探索との結果の一致と比較回数の上界を検査する。このテスト範囲で、素朴探索より比較回数が少ない入力は7,012組、同数は5,127組、多い入力は3,926組。

### Comparator

[comparator.json](comparator.json) に指定した23定理を検査する。課題側の `sorry` は残し、証明側は課題側を import しない。
Linux で bubblewrap が使える環境を用意し、変更を反映したクリーンな作業コピーで実行する。

```bash
lake comparator --paranoid
```

### Lean Beam による証明生成の試行

[使い方](beam_scripts/BeamSorry.md) に従い、別端末で `"$(lean --print-prefix)/bin/lean-beam" serve` を起動する。
起動時に `.beam` の権限について `expected 0700` と表示された場合は、`chmod 700 .beam` を実行してから再度起動する。
既存の証明を残したまま試すには、課題をコピーする。

```bash
cp -n BMSChallenge.lean BeamPractice.lean
S=beam_scripts/beam_sorry.py
python3 -B "$S" BeamPractice.lean --list
python3 -B "$S" BeamPractice.lean --sorry 4 --prompt-file BMSModel/Spec.lean
```

新規コピー直後の4番は `SearchInv.zero`。上の例は送信内容の確認まで。`--live` を加えると OpenAI API を呼び出す。`--write` を指定して保存した後は `--list` で番号を再確認する。

## ファイル構成

| ファイル | 内容 |
|---|---|
| [BMSModel.lean](BMSModel.lean) | 課題と証明で共有する定義の入口 |
| [BMSModel/Spec.lean](BMSModel/Spec.lean) | `MatchesAt`、`SearchInv`、`SearchSpec` |
| [BMSModel/Cost.lean](BMSModel/Cost.lean) | 文字比較 `eqCost` |
| [BMSModel/Naive.lean](BMSModel/Naive.lean) | 左からの照合と素朴探索 |
| [BMSModel/MatchRight.lean](BMSModel/MatchRight.lean) | 右からの照合と不一致情報 |
| [BMSModel/BadChar.lean](BMSModel/BadChar.lean) | 最右出現位置表と移動量 |
| [BMSModel/BadCharSearch.lean](BMSModel/BadCharSearch.lean) | 簡略版 BM の探索ループ |
| [BMSChallenge.lean](BMSChallenge.lean)・[BMSProofs.lean](BMSProofs.lean) | 検査対象の定理文とその証明 |
| [comparator.json](comparator.json) | 検査対象と許可公理 |
| [Playground.lean](Playground.lean) | 実行例 |
| [Tests/Naive.lean](Tests/Naive.lean)・[Tests/MatchRightTest.lean](Tests/MatchRightTest.lean)・[Tests/BadCharSearchTest.lean](Tests/BadCharSearchTest.lean) | 回帰テスト |
| [beam_scripts/](beam_scripts/) | Lean Beam と OpenAI API を使う実験用スクリプト |
