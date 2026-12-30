namespace BMS

/-- 本文 T の位置 s にパターン P 全体が収まり、各文字が一致する -/
def MatchesAt (T P : Array Char) (s : Nat) : Prop :=
  s + P.size ≤ T.size ∧
  ∀ j, j < P.size → T[s + j]? = P[j]?

/-- 位置 s より前では一致しない -/
def SearchInv (T P : Array Char) (s : Nat) : Prop :=
  ∀ k, k < s → ¬ MatchesAt T P k

/-- 返す位置は最左の一致位置。none なら一致位置は存在しない -/
def SearchSpec (T P : Array Char) : Option Nat → Prop
  | none => ∀ k, ¬ MatchesAt T P k
  | some s => MatchesAt T P s ∧ SearchInv T P s

end BMS
