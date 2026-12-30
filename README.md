# BoyerMooreStringSearch

[![Lean Action CI](https://github.com/rikitoro/BoyerMooreStringSearch/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/rikitoro/BoyerMooreStringSearch/actions/workflows/lean_action_ci.yml)

Boyer–Moore 文字列探索の正しさと文字比較回数を Lean 4 で検証するプロジェクト。
現在は第2段階まで。後で Boyer–Moore 法と比較するため、左から1文字ずつ調べる素朴探索を実装し、最左の一致位置を返すことを証明した。

## 探索の仕様

本文 `T` とパターン `P` は `Array Char` で表す。位置は0始まりで、`Char` 単位で数える。
`naiveSearch T P` の型は `TimeM Nat (Option Nat)`。

- `.ret` は最左の一致位置 `some s`。一致しない場合は `none`。
- `.time` は探索中に `eqCost` で本文とパターンの文字を比較した回数。一致・不一致をともに1回と数える。添字演算や前処理は含めない。

| 本文 | パターン | 結果 | 比較回数 |
|---|---|---|---:|
| `AAB` | `AB` | `some 1` | 4 |
| `AAAAA` | `AAA` | `some 0` | 3 |
| `HERE IS A SIMPLE EXAMPLE` | `EXAMPLE` | `some 17` | 27 |
| `ABC` | 空 | `some 0` | 0 |
| `AB` | `ABC` | `none` | 0 |

最初の例では、位置0で `A` と `A` が一致し、次の `A` と `B` が不一致になる。位置1で改めて2文字を比較するので、本文の2文字目を2回数える。

## ビルドと確認

Lean と CSLib はともに v4.37.1。elan と Git が使える環境でリポジトリ直下から実行する。依存のリビジョンは `lake-manifest.json` に固定している。

```bash
lake build
lake env lean Playground.lean
lake env lean Tests/Naive.lean
```

`lake build` の既定ターゲットは `BMSProofs`。`Playground.lean` は小例を `#eval` と `#guard` で確認する。
`Tests/Naive.lean` は A・B からなる本文長0〜7、パターン長0〜5の全16,065組と固定例13件について、探索結果と比較回数をリストによる参照実装と照合する。

## ファイル構成

| ファイル | 内容 |
|---|---|
| [BMSModel.lean](BMSModel.lean) | 課題と証明で共有する定義の入口 |
| [BMSModel/Cost.lean](BMSModel/Cost.lean) | 文字比較 `eqCost` |
| [BMSModel/Spec.lean](BMSModel/Spec.lean) | 完全一致 `MatchesAt`、探索の不変条件 `SearchInv`、最左一致の仕様 `SearchSpec` |
| [BMSModel/Naive.lean](BMSModel/Naive.lean) | 1か所の照合 `matchLeft` と素朴探索 `naiveSearch` |
| [BMSChallenge.lean](BMSChallenge.lean) | 検査する定理文。課題側の `sorry` は残す |
| [BMSProofs.lean](BMSProofs.lean) | 同じ定理の証明と補題 |
| [comparator.json](comparator.json) | 検査対象の9定理と許可公理 |
| [Playground.lean](Playground.lean)・[Tests/Naive.lean](Tests/Naive.lean) | 実行例と回帰テスト |
| [beam_scripts/](beam_scripts/) | Lean Beam と OpenAI API による証明生成の試行 |

## 証明の流れ

1. `eqCost_ret` と `eqCost_time` で、1文字の比較結果と比較回数をそれぞれ示す。
2. `SearchSpec.unique` で、仕様を満たす結果が一意に決まることを示す。今後、別の探索法について同じ仕様を証明すれば、返り値の一致が従う。
3. `matchLeft_correct` で、位置 `s` での照合に成功することと `MatchesAt T P s` が同値であることを示す。
4. `SearchInv T P s` は「位置 `s` より前に一致がない」という条件。`SearchInv.zero` と `SearchInv.step` でこの条件を保ち、`naive_correct` で最左一致と不在時の正しさを示す。
5. `naive_empty` と `naive_tooLong` で、空パターンと本文より長いパターンの結果、および比較回数が0であることを示す。

### Comparator

Linux 上で bubblewrap が利用できる環境を使う。独立に検査する場合は、変更を反映したクリーンな作業コピーで実行する。

```bash
lake comparator --paranoid
```

### Lean Beam で試す

[使い方](beam_scripts/BeamSorry.md) に従い、別端末で `"$(lean --print-prefix)/bin/lean-beam" serve` を起動する。課題をコピーすれば、既存の証明を残したまま試せる。

```bash
cp -n BMSChallenge.lean BeamPractice.lean
S=beam_scripts/beam_sorry.py
python3 -B "$S" BeamPractice.lean --list
python3 -B "$S" BeamPractice.lean --sorry 4 --prompt-file BMSModel/Spec.lean
```

コピー直後の4番は `SearchInv.zero`。上の例は送信内容の確認まで。`--live` を加えると OpenAI API を呼び出す。保存は `--write` を指定した場合のみ。保存後は `--list` で番号を再確認する。

## 次の段階

第3段階では、1か所の照合が高々 `P.size` 回で終わることを示し、素朴探索全体の比較回数について次の上界を証明する。

```lean
(naiveSearch T P).time ≤ (T.size + 1 - P.size) * P.size
```

候補数を `T.size + 1 - P.size` とするのは、自然数の減算でパターンの方が長い場合にも0を得るため。その後、右からの照合と不一致文字規則に進む。
