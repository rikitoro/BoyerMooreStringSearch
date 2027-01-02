import BMSModel.MatchRight
import BMSModel.BadChar

open Cslib.Algorithms.Lean

namespace BMS

/-- 位置 s から最大 fuel 回、右からの照合を行う -/
def badCharAux (T P : Array Char) (tab : BadCharTable) (s fuel : Nat) :
  TimeM Nat (Option Nat) :=
  match fuel with
  | 0 => pure none
  | r + 1 =>
    if fits : s + P.size ≤ T.size then do
      match ← matchRight T P s fits with
      | .matched => return some s
      | .mismatch j c =>
        badCharAux T P tab (s + badCharShift tab j c) r
    else
      pure none

/-- 不一致文字規則だけを用いた Boyer-Moore 探索 -/
def badCharSearch (T P : Array Char) : TimeM Nat (Option Nat) :=
  if T.size < P.size then
    pure none
  else
    let tab := buildBadChar P
    badCharAux T P tab 0 (T.size + 1 - P.size)

end BMS
