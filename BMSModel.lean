import Cslib.Algorithms.Lean.TimeM

open Cslib.Algorithms.Lean

namespace BMS

/-- 探索中の本文とパターンの文字比較を 1 回と数える -/
def eqCost (a b : Char) : TimeM Nat Bool := do
  TimeM.tick 1
  return (a = b)


end BMS
