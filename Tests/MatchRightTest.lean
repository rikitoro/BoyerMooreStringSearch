import BMSModel

open BMS

namespace RightTest

/-- 小例用：パターンが収まらない位置では matchRight を呼ばない -/
private def runAt (text pat : String) (s : Nat) : Option (RightResult × Nat) :=
  let T := text.toList.toArray
  let P := pat.toList.toArray
  if fits : s + P.size ≤ T.size then
    let x := matchRight T P s fits
    some (x.ret, x.time)
  else
    none


#guard runAt "AAB" "AB" 0 == some (.mismatch 1 'A', 1)
#guard runAt "AAB" "AB" 1 == some (.matched, 2)
#guard runAt "HERE IS A SIMPLE EXAMPLE" "EXAMPLE" 9 == some (.mismatch 2 'I', 5)
#guard runAt "AAAAA" "BAAAA" 0 == some (.mismatch 0 'A', 5)
#guard runAt "あ🍵仙台" "🍵仙台" 1 == some (.matched, 3)
#guard runAt "ABC" "" 3 == some (.matched, 0)
#guard runAt "" "" 0 == some (.matched, 0)
#guard runAt "AB" "ABC" 0 == none
#guard runAt "ABC" "BC" 2 == none

/-- 左から全位置を調べ、一番右の不一致から期待する結果と比較回数を求める -/
private def reference (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  RightResult × Nat := Id.run do
  let mut expected : RightResult × Nat := (.matched, P.size)
  for h : j in [:P.size] do
    have hp : j < P.size := h.upper
    have ht : s + j < T.size := by omega
    if T[s + j] != P[j] then
      expected := (.mismatch j T[s + j], P.size - j)
  return expected

private def words : Nat → List (Array Char)
  | 0 => [#[]]
  | n + 1 => (words n).flatMap fun w ↦ [w.push 'A', w.push 'B']

/-- 本文長 0~7、パターン長 0~5 で、パターン全体が収まる全開始位置を検査する -/
private def run : IO Unit := do
  let texts := (List.range 8).flatMap words
  let patterns := (List.range 6).flatMap words
  let mut count := 0
  for T in texts do
    for P in patterns do
      for s in [:T.size + 1] do
        if fits : s + P.size ≤ T.size then
          let expected := reference T P s fits
          let x := matchRight T P s fits
          unless (x.ret, x.time) == expected do
            throw <| IO.userError s!"{T} / {P} / s={s}: expected {repr expected}, got {repr (x.ret, x.time)}"
          count := count + 1
  unless count == 48213 do throw <| IO.userError s!"unexpected count: {count}"
  IO.println s!"PASS: {count} alignments"

#eval run

end RightTest
