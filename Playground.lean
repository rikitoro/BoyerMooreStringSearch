import BMSModel

open Cslib.Algorithms.Lean
open BMS

#check TimeM.tick
#check TimeM.ret_bind
#check TimeM.time_bind

private def observe {α : Type} (x : TimeM Nat α) : α × Nat :=
  (x.ret, x.time)

-- Step 1
#eval observe (eqCost 'A' 'A')
#eval observe (eqCost 'A' 'B')
#guard observe (eqCost 'A' 'A') == (true, 1)
#guard observe (eqCost 'A' 'B') == (false, 1)

-- Step 2
private def runNaive (t p : String) : Option Nat × Nat :=
  observe <| naiveSearch t.toList.toArray p.toList.toArray

#guard observe (matchLeft #['A', 'A', 'B'] #['A', 'B'] 0) == (false, 2)
#guard observe (matchLeft #['A', 'A', 'B'] #['A', 'B'] 1) == (true, 2)
#guard runNaive "AAB" "AB" == (some 1, 4)

#eval runNaive "HERE IS A SIMPLE EXAMPLE" "EXAMPLE"
#guard runNaive "HERE IS A SIMPLE EXAMPLE" "EXAMPLE" == (some 17, 27)
#guard runNaive "AAAAAAAAAAAAAAAAAAAA" "BAAAA" == (none, 16)
#guard runNaive "AAAAAAAAAAAAAAAAAAAA" "AAAAB" == (none, 80)
#guard runNaive "TEXTAABBABAB" "ABAB" == (some 8, 15)
#guard runNaive "AAAAA" "AAA" == (some 0, 3)
#guard runNaive "AB" "ABC" == (none, 0)
#guard runNaive "ABC" "" == (some 0, 0)
#guard runNaive "" "" == (some 0, 0)
#guard runNaive "" "A" == (none, 0)
#guard runNaive "あ🍵仙台🍵仙台" "🍵仙台" == (some 1, 4)


-- Step 4
#eval observe <| matchRight #['A', 'A', 'B'] #['A', 'B'] 0 (by decide) -- (.mismatch 1 'A', 1)
#eval observe <| matchRight #['A', 'A', 'B'] #['A', 'B'] 1 (by decide) -- (.matched, 2)
#eval observe <| matchRight #['A', 'A', 'B'] #[] 0 (by decide) -- (.matched, 0)


-- Step 4-5
private def exTable :=
  buildBadChar "EXAMPLE".toList.toArray

-- 最右出現位置 + 1
#guard exTable.getD 'E' 0 == 7
#guard exTable.getD 'X' 0 == 2
#guard exTable.getD 'I' 0 == 0

-- 不一致文字規則
#guard badCharShift exTable 2 'I' == 3
#guard badCharShift exTable 6 'M' == 3
#guard badCharShift exTable 2 'E' == 1
#guard badCharShift exTable 0 'Z' == 1

-- 空パターン
#guard (buildBadChar #[]).getD 'A' 0 == 0


-- Step 4-8
private def runBadChar (t p : String) : Option Nat × Nat :=
  observe <| badCharSearch t.toList.toArray p.toList.toArray

#eval runBadChar "Here IS A SIMPLE EXAMPLE" "EXAMPLE"

#guard runBadChar "Here IS A SIMPLE EXAMPLE" "EXAMPLE" == (some 17, 15)
#guard runBadChar "XXABC" "ABC" == (some 2, 4)
#guard runBadChar "AAAAA" "AAA" == (some 0, 3)

#guard runBadChar "AAAAAAAAAAAAAAAAAAAA" "BAAAA" == (none, 80)
#guard runBadChar "AAAAAAAAAAAAAAAAAAAA" "AAAAB" == (none, 16)

#guard runBadChar "ABC" "" == (some 0, 0)
#guard runBadChar "" "" == (some 0, 0)
#guard runBadChar "AB" "ABC" == (none, 0)

#guard runBadChar "あ🍵仙台🍵仙台" "🍵仙台" == (some 1, 4)
