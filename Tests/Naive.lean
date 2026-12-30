import BMSModel
open BMS

namespace Regression

/-- テスト用の参照実装
    List で全候補の窓を切り出し最初の一致を求める
    比較回数は各窓とパターンの共通接頭辞の長さから計算する -/
def reference (t p : List Char) : Option Nat × Nat := Id.run do
  let starts := (List.range (t.length + 1)).filter fun s ↦ s + p.length ≤ t.length
  let windows := starts.map fun s ↦ (s, (t.drop s).take p.length)
  let result := (windows.find? (fun w ↦ w.2 == p)).map Prod.fst
  -- 一致位置までの窓を含める。見つからない場合は全候補を使う
  let inspected := windows.take ((result.getD t.length) + 1)
  let comparisons := inspected.map fun w ↦
    let common := ((w.2.zip p).takeWhile fun pair ↦ pair.1 == pair.2).length
    min p.length (common + 1)
  return (result, comparisons.sum)

-- #eval reference "HERE IS A SIMPLE EXAMPLE".toList "EXAMPLE".toList  -- (some 17, 27)

def binaryWords : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 =>
    (binaryWords n).flatMap fun w ↦ ['A' :: w, 'B' :: w]

def suite : List (String × String × Option Nat × Nat) :=
  [ ("HERE IS A SIMPLE EXAMPLE", "EXAMPLE", some 17, 27)
  , ("AAAAAAAAAAAAAAAAAAAA", "BAAAA", none, 16)
  , ("AAAAAAAAAAAAAAAAAAAA", "AAAAB", none, 80)
  , ("TEXTAABBABAB", "ABAB", some 8, 15)
  , ("AAAAA", "AAA", some 0, 3)
  , ("AB", "ABC", none, 0)
  , ("あ🍵仙台🍵仙台", "🍵仙台", some 1, 4)
  , ("😀a😀b", "😀b", some 2, 5)
  , ("海🇯🇵空", "空", some 3, 4)
  , ("e\u0301", "é", none, 2)
  , ("", "", some 0, 0)
  , ("あ", "", some 0, 0)
  , ("", "東", none, 0)
  ]


def check (t p : List Char) (expected : Option Nat × Nat) : IO Unit := do
  let actual := naiveSearch t.toArray p.toArray
  unless (actual.ret, actual.time) == expected do
    throw <| IO.userError s!"{t} / {p} expected {expected}, got {(actual.ret, actual.time)}"


def run : IO Unit := do
  let texts := (List.range 8).flatMap binaryWords
  let patterns := (List.range 6).flatMap binaryWords
  let mut count := 0
  for t in texts do
    for p in patterns do
      let expected := reference t p
      check t p expected
      count := count + 1
  unless count == 16065 do throw <| IO.userError s!"count {count}"
  for (t, p, r, c) in suite do
    unless reference t.toList p.toList == (r, c) do
      throw <| IO.userError s!"invalid fixture {t} / {p} vs {reference t.toList p.toList}"
    check t.toList p.toList (r, c)
  IO.println s!"PASS: {texts.length} x {patterns.length} = {count} binary pairs, plus {suite.length} fixtures"


#eval run


end Regression
