# Lean Beam と OpenAI API で `sorry` を1つだけ試す

対象は [BoyerMooreStringSearch](https://github.com/rikitoro/BoyerMooreStringSearch) のような Lean 4.37.1 の Lake プロジェクトです。前回の NcmBeam と同様、モデルが次の1手を提案し、手元の Lean Beam が判定します。今回は [beam_sorry.py](beam_sorry.py) の1ファイルで動きます。前回の Python ファイルは不要です。

| やりたいこと | 指定 | OpenAI に送信 | 元の Lean ファイル |
|---|---|---|---|
| 対象を確認する | `--list` | なし | 変更なし |
| 初回のリクエストを読む | `--sorry 1` | なし | 変更なし |
| 手元の候補を試す | `--sorry 1 --replay` | なし | 変更なし |
| 証明を生成する | `--sorry 1 --live` | あり | 変更なし |
| 検査後に保存する | `--replay` または `--live` に `--write` を追加 | `--live` のときだけ | 選んだ1か所を置換 |

## 1. 準備する

Ubuntu または WSL2 の Bash を想定しています。`beam_sorry.py` をリポジトリ直下の `beam_scripts/` に置きます。以下は両端末とも `lakefile.lean` のあるディレクトリで実行します。このガイドも同じフォルダに置くと、冒頭のリンクが使えます。

### 端末 A で Beam を起動

```bash
lean --version
lake build BMSModel BMSProofs
"$(lean --print-prefix)/bin/lean-beam" serve
```

この端末はそのままにします。初回ビルドでは依存の取得に時間がかかります。未証明の定理について `declaration uses sorry` の警告が出るのは想定どおりです。終了時は端末 A で Ctrl+C を押します。

### 端末 B で対象を確認

```bash
S=beam_scripts/beam_sorry.py
python3 -B "$S" BMSProofs.lean --list
```

[対象ファイルの初期状態](https://github.com/rikitoro/BoyerMooreStringSearch/blob/504b1f616f01c41f5c102373101ca3a03f812d81/BMSProofs.lean) での表示です。

```text
BMSProofs.lean  sorry 2 件
  1  9行 3列  ⊢ (eqCost a b).ret = true ↔ a = b
  2  13行 3列  ⊢ (eqCost a b).time = 1
```

`--sorry 1` と `--line 9` はこの時点で同じ `eqCost_ret` を指します。どちらも **1始まり** です。Beam の `todo` を使うのでコメント中の `sorry` は数えません。1つ保存すると一覧の番号が変わります。次の試行前にもう一度 `--list` を実行してください。

## 2. まず無料で試す

追加の Python パッケージは不要です。最初の例では、仮定とゴールに加えて `BMSModel.lean` の内容と日本語のヒントを初回リクエストに含め、送信前に表示します。

```bash
python3 -B "$S" BMSProofs.lean --sorry 1 \
  --prompt-file BMSModel.lean \
  --prompt 'eqCost の定義を展開し、TimeM の簡約補題を利用してください。'
```

次のコマンドは1行ずつ手元の候補を試します。わざと誤った1手目を入れました。Beam が却下した後、同じゴールで2手目を試し、成功すれば `Beam goals = []` とファイル全体の検査結果を表示します。

```bash
printf '%s\n' 'exact notInScope' 'simp [eqCost]' |
  python3 -B "$S" BMSProofs.lean --line 9 --replay
```

## 3. OpenAI API で生成する

前回の OpenAI 用仮想環境があれば、その環境を再利用できます。新しく作る場合だけ次を実行します。

```bash
python3 -m venv "$HOME/.venvs/lean-beam"
source "$HOME/.venvs/lean-beam/bin/activate"
python3 -m pip install -U openai
```

最初は呼び出しを2回までに絞り、出力だけ確認します。環境変数 `OPENAI_API_KEY` が未設定の場合は対話端末でキーの非表示入力を求めます。ソースやコマンドにキーを書き込む必要はありません。

```bash
python3 -B "$S" BMSProofs.lean --sorry 1 --live --max-calls 2 \
  --prompt-file BMSModel.lean \
  --prompt 'eqCost を展開して、短い証明を優先してください。'
```

`--prompt` と `--prompt-file` はどちらも任意です。例えば、まだ2か所とも残っていれば、次のコマンドで `eqCost_time` をヒントなしで試せます。

```bash
python3 -B "$S" BMSProofs.lean --sorry 2 --live --max-calls 2
```

- `--live` は従量課金です。既定モデルは前回と同じ `gpt-5.4-mini` です。`--model` で変更する場合は Responses API、構造化出力、`reasoning.effort=low` に対応するモデルを選びます。
- 1回の問い合わせで1手を求めます。既定の試行上限は失敗を含めて6回で、`--max-calls` に1〜12を指定できます。再生時にも同じ上限を使います。SDK の自動リトライは無効です。
- 送信するのは指示、仮定と目標、採用した手、現在の状態で失敗した候補とその理由、追加のヒント、`--prompt-file` に指定したファイルの全文です。対象ファイルや import 先の全文を自動で添付しません。機密情報は資料に含めないでください。
- 生成に失敗した場合は直前の状態を維持し、次の問い合わせに失敗理由を加えます。上限に達したら未完成のまま終了し、元ファイルは変更しません。

## 4. 採用したい証明を保存する

表示された「証明候補」が `simp [eqCost]` なら、次のように再生して保存できます。API の再呼び出しはありません。複数手なら `printf` に各手を1引数ずつ並べます。

```bash
printf '%s\n' 'simp [eqCost]' |
  python3 -B "$S" BMSProofs.lean --sorry 1 --replay --write
git diff -- BMSProofs.lean
python3 -B "$S" BMSProofs.lean --list
```

初期状態から1つ目を保存すると、残った `eqCost_time` が **1番** になります。一覧で確認したうえで、次のように生成と保存をまとめて実行することもできます。こちらは新たに API を呼びます。

```bash
python3 -B "$S" BMSProofs.lean --sorry 1 --live --write --max-calls 2 \
  --prompt-file BMSModel.lean
```

候補は毎回、採用済みの手と合わせて元の位置から Beam の `run-at` で試します。ゴールが消えたら、変更案を `lake env lean --stdin` に渡してファイル全体を検査します。`--write` 時は変更前の内容を `.lake/beam-backups/` に退避し、保存後に Beam で再同期して、ほかの `sorry` が想定位置に残っているかも確認します。別の編集を検出した場合は上書きしません。

## 5. 最後の確認

`BMSChallenge.lean` は課題側なのでそのままにします。解答側の2定理が両方とも完成したら、従来どおりプロジェクト側で次を実行します。

```bash
lake build BMSChallenge BMSProofs
lake comparator
lake comparator --paranoid
```

1か所のゴールが閉じても、証明がほかの未証明定理に依存する可能性があります。スクリプトは Comparator を自動実行しません。

### 試行範囲とトラブル時の確認

- 目標が1つの箇所から始めます。単独行の `sorry`、`by sorry`、`:= sorry`、`· sorry` のような行末の形に対応しています。行末の `--` コメントは残ります。入り組んだ項の内部や、複数の穴をまとめて埋める用途は対象外です。
- `simp`、`unfold`、`exact`、`intro`、`grind`、`omega` などの短い1行タクティクを受け付けます。許可する先頭語はスクリプトの `TACTICS` で確認できます。構文の制限は OS の隔離機能ではありません。信頼できるプロジェクトで試してください。
- Beam に接続できない場合は、同じディレクトリで端末 A が稼働しているか確認します。通常は同梱の実行ファイルを自動検出します。別のパスを使う場合は、端末 B の環境変数 `BEAM` で指定します。
<!-- - 検証には上記コミットのコピーと、マニフェストが指定する各リビジョンのソースをローカル依存として使用しました。Lean 4.37.1 と Lean Beam 0.2.0 で2定理の再生・保存・再ビルドを確認しました。OpenAI SDK の処理は模擬応答で検査し、実際の API 通信や課金は行っていません。 -->

[Lean Beam CLI](https://github.com/leanprover/lean-beam/blob/main/docs/workflow/workflow-details.md) · [OpenAI Python SDK](https://github.com/openai/openai-python) · [Structured Outputs](https://developers.openai.com/api/docs/guides/structured-outputs)
