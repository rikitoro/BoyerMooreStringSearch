import BMSModel.Cost

open Cslib.Algorithms.Lean

namespace BMS

/-- 位置 s に合わせた P のうち、添え字 j から残り rem 文字を左から照合する -/
def matchLeftAux (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  (j rem : Nat) (len : j + rem = P.size) : TimeM Nat Bool :=
  match rem with
  | 0 => pure true
  | r + 1 => do
    have ht : s + j < T.size := by omega
    have hp : j < P.size := by omega
    if ← eqCost T[s + j] P[j] then -- 比較演算(カウント+1)
      matchLeftAux T P s fits (j + 1) r (by omega)
    else
      return false

/-- 位置 s での照合。パターン全体が収まらない場合は比較を行わない -/
def matchLeft (T P : Array Char) (s : Nat) : TimeM Nat Bool :=
  if fits : s + P.size ≤ T.size then
    matchLeftAux T P s fits 0 P.size (by omega)
  else
    pure false


/-- 位置 s から最大 fuel 個の候補を左から順に調べる -/
def naiveAux (T P : Array Char) (s : Nat) (fuel : Nat) : TimeM Nat (Option Nat) :=
  match fuel with
  | 0 => pure none
  | r + 1 => do
    if ← matchLeft T P s then
      return some s
    else
      naiveAux T P (s + 1) r

/-- 素朴探索。P が T より長いときは候補数(fuel) 0 とする (Nat の減算) -/
def naiveSearch (T P : Array Char) : TimeM Nat (Option Nat) :=
  naiveAux T P 0 (T.size + 1 - P.size)

end BMS
