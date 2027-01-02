import BMSModel

-- 課題側の定理文
namespace BMS

theorem eqCost_ret (a b : Char) :
  (eqCost a b).ret = true ↔ a = b := by
  sorry

theorem eqCost_time (a b : Char) :
  (eqCost a b).time = 1 := by
  sorry


/-- 探索結果は一意 -/
theorem SearchSpec.unique {T P : Array Char} {r₁ r₂ : Option Nat}
  (h₁ : SearchSpec T P r₁) (h₂ : SearchSpec T P r₂) :
  r₁ = r₂ := by
  sorry

/-- 位置 0 より前で一致しない(位置がない) -/
theorem SearchInv.zero (T P : Array Char) : SearchInv T P 0 := by
  sorry

/-- 位置 s で失敗したら s + 1 より前に一致はない -/
theorem SearchInv.step {T P : Array Char} {s : Nat}
  (inv : SearchInv T P s) (miss : ¬ MatchesAt T P s) :
  SearchInv T P (s + 1) := by
  sorry

/-- 1か所の照合が成功することと、その位置での完全一致は同値 -/
theorem matchLeft_correct (T P : Array Char) (s : Nat) :
  (matchLeft T P s).ret = true ↔ MatchesAt T P s := by
  sorry

/-- 素朴探索は最左の一致位置を返し、一致位置がなければ none を返す -/
theorem naive_correct (T P : Array Char) :
  SearchSpec T P (naiveSearch T P).ret := by
  sorry

/-- 空のパターンは位置 0 で直ちに成功する。比較回数は 0 (pure) -/
theorem naive_empty (T : Array Char) :
  naiveSearch T #[] = pure (some 0) := by
  sorry

/-- パターンが本文よりも長い場合は一致せず、比較回数は 0 -/
theorem naive_tooLong (T P : Array Char) (h : T.size < P.size) :
  naiveSearch T P = pure none := by
  sorry

/-- 位置 s での文字比較回数はパターン長以下 -/
theorem matchLeft_time_le (T P : Array Char) (s : Nat) :
  (matchLeft T P s).time ≤ P.size := by
  sorry

/-- 素朴探索の文字比較回数は候補数とパターン長の積以下 -/
theorem naive_time_le (T P : Array Char) :
  (naiveSearch T P).time ≤ (T.size + 1 - P.size) * P.size := by
  sorry

/-- 位置 s で右からの照合が成功することと、完全一致は同値 -/
theorem matchRight_correct
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  (matchRight T P s fits).ret = .matched ↔
  MatchesAt T P s := by
  sorry

/-- 右からの照合で返した不一致位置と、その右側の一致 -/
theorem matchRight_mismatch
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  {j : Nat} {c : Char}
  (h : (matchRight T P s fits).ret = .mismatch j c) :
  j < P.size ∧
  T[s + j]? = some c ∧
  P[j]? ≠ some c ∧
  ∀ k, j < k → k < P.size → T[s + k]? = P[k]? := by
  sorry


/-- 右からの照合結果ごとの正確な文字比較回数 -/
theorem matchRight_time_eq
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  (matchRight T P s fits).time =
    P.size - (matchRight T P s fits).ret.unchecked := by
  sorry

/-- 右からの照合の文字比較回数はパターン長以下 -/
theorem matchRight_time_le
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  (matchRight T P s fits).time ≤ P.size := by
  sorry

/-- 不一致文字規則は少なくとも 1、最大で j + 1 だけ進む -/
theorem badCharShift_bounds
  (tab : BadCharTable) (j : Nat) (c : Char) :
  1 ≤ badCharShift tab j c ∧
  badCharShift tab j c ≤ j + 1 := by
  sorry

/-- 表の値はパターン中の最右出現位置 + 1 (不在なら 0) -/
theorem buildBadChar_correct (P : Array Char) (c : Char) :
  let r := (buildBadChar P).getD c 0
  (∀ i, i < P.size → P[i]? = some c → i < r) ∧
  r ≤ P.size ∧
  (0 < r → P[r - 1]? = some c) := by
  sorry

/-- 表から 0 を得るのは、文字 c が　P に一度も現れないときに限る -/
theorem buildBadChar_eq_zero_iff (P : Array Char) (c : Char) :
  (buildBadChar P).getD c 0 = 0 ↔
  ∀ i, i < P.size → P[i]? ≠ some c := by
  sorry


/-- 位置 s で不一致なら、s から次の候補の直前まで一致しない -/
theorem badCharShift_safe
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  {j : Nat} {c : Char}
  (h : (matchRight T P s fits).ret = .mismatch j c)
  {k : Nat} (hsk : s ≤ k)
  (hk : k < s + badCharShift (buildBadChar P) j c) :
  ¬ MatchesAt T P k := by
  sorry

/-- 不一致文字規則による移動後も探索の不変条件が成立する -/
theorem SearchInv.badCharStep
  {T P : Array Char} {s : Nat} (inv : SearchInv T P s)
  (fits : s + P.size ≤ T.size)
  {j : Nat} {c : Char}
  (h : (matchRight T P s fits).ret = .mismatch j c) :
  SearchInv T P (s + badCharShift (buildBadChar P) j c) := by
  sorry

open Cslib.Algorithms.Lean in
/-- 簡略版 BM は最左の一致位置を返し、一致しないときは none を返す -/
theorem badChar_correct (T P : Array Char) :
  SearchSpec T P (badCharSearch T P).ret := by
  sorry

/-- 簡略版 BM と素朴探索の返す位置は等しい -/
theorem badChar_eq_naive (T P : Array Char) :
  (badCharSearch T P).ret = (naiveSearch T P).ret := by
  sorry

/-- 簡略版 BM の文字比較回数は候補数とパターン長の積以下 -/
theorem badChar_time_le (T P : Array Char) :
  (badCharSearch T P).time ≤ (T.size + 1 - P.size) * P.size := by
  sorry

end BMS
