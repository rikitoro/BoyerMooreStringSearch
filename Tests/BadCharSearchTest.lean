import BMSModel

open BMS

namespace BadCharTest

private def words : Nat → List (Array Char)
  | 0 => [#[]]
  | n + 1 =>
    (words n).flatMap fun w ↦ [w.push 'A', w.push 'B']

private def run : IO Unit := do
  let texts := (List.range 8).flatMap words
  let patterns := (List.range 6).flatMap words
  let mut count := 0
  let mut fewer := 0
  let mut same := 0

  for T in texts do
    for P in patterns do
      let x := badCharSearch T P
      let y := naiveSearch T P

      -- 探索結果の一致
      unless x.ret == y.ret do
        throw <| IO.userError s!"{T} / {P}: {x.ret} vs {y.ret}"

      -- 比較回数の上界
      unless x.time ≤ (T.size + 1 - P.size) * P.size do
        throw <| IO.userError s!"{T} / {P}: time = {x.time}"

      -- 素朴探索との比較
      if x.time < y.time then fewer := fewer + 1
      if x.time == y.time then same := same + 1
      count := count + 1

  unless count == 16065 do
    throw <| IO.userError s!"count = {count}"

  IO.println s!"PASS: {count} binary pairs"
  IO.println s!"fewer = {fewer}, same = {same}, more = {count - fewer - same}"


#eval run

end BadCharTest
