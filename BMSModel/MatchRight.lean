import BMSModel.Cost

open Cslib.Algorithms.Lean

namespace BMS

/-- 右から照合した結果。j はパターン内の添え字、c は本文の文字 T[s + j] -/
inductive RightResult where
  | matched
  | mismatch (j : Nat) (c : Char)
  deriving Repr, DecidableEq

/-- P の先頭 rem 文字を、位置 s に合わせて右端から調べる -/
def matchRightAux (T P : Array Char) (s : Nat)
  (fits : s + P.size ≤ T.size)
  (rem : Nat) (hrem : rem ≤ P.size) :
  TimeM Nat RightResult :=
  match rem with
  | 0 => pure .matched
  | j + 1 => do
    have hp : j < P.size := by omega
    have ht : s + j < T.size := by omega
    let c := T[s + j]
    if ← eqCost c P[j] then
      matchRightAux T P s fits j (by omega)
    else
      return .mismatch j c

/-- P 全体が本文に収まる位置 s で、右から左に照合する -/
def matchRight (T P : Array Char) (s : Nat)
  (fits : s + P.size ≤ T.size) :
  TimeM Nat RightResult :=
  matchRightAux T P s fits P.size (by omega)

/--右からの照合で比較せずに残った先頭部分の文字数 -/
def RightResult.unchecked : RightResult → Nat
  | .matched => 0
  | .mismatch j _ => j

end BMS
