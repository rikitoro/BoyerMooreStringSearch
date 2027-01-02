import BMSModel

-- 証明をこちらに書く
-- BMSChallenge は import しない
namespace BMS

theorem eqCost_ret (a b : Char) :
  (eqCost a b).ret = true ↔ a = b := by
  simp [eqCost]

theorem eqCost_time (a b : Char) :
  (eqCost a b).time = 1 := by
  simp [BMS.eqCost]


/-- 探索結果は一意 -/
theorem SearchSpec.unique {T P : Array Char} {r₁ r₂ : Option Nat}
  (h₁ : SearchSpec T P r₁) (h₂ : SearchSpec T P r₂) :
  r₁ = r₂ := by
  cases r₁
  cases r₂
  rfl
  grind [SearchSpec]
  cases r₂
  grind [SearchSpec]
  grind [SearchSpec, SearchInv]

/-- 位置 0 より前で一致しない(位置がない) -/
theorem SearchInv.zero (T P : Array Char) : SearchInv T P 0 := by
  simp [SearchInv]

/-- 位置 s で失敗したら s + 1 より前に一致はない -/
theorem SearchInv.step {T P : Array Char} {s : Nat}
  (inv : SearchInv T P s) (miss : ¬ MatchesAt T P s) :
  SearchInv T P (s + 1) := by
  intro k hk
  intro h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
  exact (inv k hk h)
  exact (miss h)

/-- 1か所の照合が成功することと、その位置での完全一致は同値 -/
theorem matchLeft_correct (T P : Array Char) (s : Nat) :
  (matchLeft T P s).ret = true ↔ MatchesAt T P s := by
  unfold matchLeft MatchesAt
  cases le_or_gt (s + P.size) T.size
  simp_all
  rw [matchLeftAux.eq_def]
  cases Nat.eq_zero_or_pos P.size
  simp_all
  subst P
  rfl
  rw [← matchLeftAux.eq_def]
  rw [matchLeftAux.eq_def]
  rw [← matchLeftAux.eq_def]
  rw [matchLeftAux.eq_def]
  rw [← matchLeftAux.eq_def]
  rw [matchLeftAux.eq_def]
  cases P
  rw [← matchLeftAux.eq_def]
  rw [matchLeftAux.eq_def]
  cases List.eq_nil_or_concat (Array.toList (T.extract s s))
  rw [← matchLeftAux.eq_def]
  have haux := @matchLeftAux.eq_def
  obtain aux : ∀ (P : Array Char) (fits : s + P.size ≤ T.size) (r j : ℕ) (len : j + r = P.size), (matchLeftAux T P s fits j r len).ret = true ↔ ∀ (k : ℕ) (hk : k < P.size), j ≤ k → T[s + k]? = some P[k]
  intro P fits r
  apply Nat.rec (motive := fun r => ∀ (j : ℕ) (len : j + r = P.size), (matchLeftAux T P s fits j r len).ret = true ↔ ∀ (k : ℕ) (hk : k < P.size), j ≤ k → T[s + k]? = some P[k])
  intro j len
  rw [haux]
  constructor
  grind
  exact fun _ => rfl
  intro n ih j len
  rw [haux]
  simp [eqCost]
  grind [Array.getElem?_eq_getElem]
  grind
  simp_all [Array.extract_empty_of_stop_le_start, List.concat_eq_append]
  simp_all [Nat.not_le]
  simp_all [not_le_of_gt]

/-- 素朴探索は最左の一致位置を返し、一致位置がなければ none を返す -/
theorem naive_correct (T P : Array Char) :
  SearchSpec T P (naiveSearch T P).ret := by
  unfold naiveSearch
  obtain aux : ∀ (r s : Nat), SearchInv T P s → T.size + 1 ≤ s + r + P.size → SearchSpec T P (naiveAux T P s r).ret
  apply Nat.rec (motive := fun r => ∀ s : Nat, SearchInv T P s → T.size + 1 ≤ s + r + P.size → SearchSpec T P (naiveAux T P s r).ret)
  intro s inv h
  grind [naiveAux, SearchSpec, SearchInv, MatchesAt]
  intro n ih s inv h
  rw [naiveAux]
  simp [matchLeft_correct]
  grind [matchLeft_correct, SearchSpec, SearchInv.step]
  grind [SearchInv.zero]

/-- 空のパターンは位置 0 で直ちに成功する。比較回数は 0 (pure) -/
theorem naive_empty (T : Array Char) :
  naiveSearch T #[] = pure (some 0) := by
  rfl

/-- パターンが本文よりも長い場合は一致せず、比較回数は 0 -/
theorem naive_tooLong (T P : Array Char) (h : T.size < P.size) :
  naiveSearch T P = pure none := by
  simp [naiveSearch, h]
  simp [Nat.sub_eq_zero_of_le h, naiveAux]


open Cslib.Algorithms.Lean in
private theorem matchLeftAux_time_le
  (T P : Array Char) (s : Nat)
  (fits : s + P.size ≤ T.size)
  (j rem : Nat) (len : j + rem = P.size) :
  (matchLeftAux T P s fits j rem len).time ≤ rem := by
  induction rem generalizing j
  simp [matchLeftAux]
  simp only [matchLeftAux, TimeM.time_bind, eqCost_time]
  split
  grind
  simp

/-- 位置 s での文字比較回数はパターン長以下 -/
theorem matchLeft_time_le (T P : Array Char) (s : Nat) :
  (matchLeft T P s).time ≤ P.size := by
  unfold matchLeft
  split
  apply matchLeftAux_time_le
  exact Nat.zero_le P.size

open Cslib.Algorithms.Lean in
/-- 位置 s から最大 fuel この候補を調べるときの文字比較回数の上界 -/
private theorem naiveAux_time_le
  (T P : Array Char) (s fuel : Nat) :
  (naiveAux T P s fuel).time ≤ fuel * P.size := by
  induction fuel generalizing s
  simp [naiveAux]
  simp [naiveAux, Nat.succ_mul]
  have h := matchLeft_time_le T P s
  split
  exact h.trans (Nat.le_add_left _ _)
  grind

/-- 素朴探索の文字比較回数は候補数とパターン長の積以下 -/
theorem naive_time_le (T P : Array Char) :
  (naiveSearch T P).time ≤ (T.size + 1 - P.size) * P.size := by
  simpa [naiveSearch] using naiveAux_time_le T P 0 (T.size + 1 - P.size)


open Cslib.Algorithms.Lean in
/-- 右から照合して成功することと先頭 rem 文字の一致は同値 -/
private theorem matchRightAux_matched_iff
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  (rem : Nat) (hrem : rem ≤ P.size) :
  (matchRightAux T P s fits rem hrem).ret = .matched ↔
  ∀ k, k < rem → T[s + k]? = P[k]? := by
  induction rem
  simp [matchRightAux]
  rename_i n ih
  simp [matchRightAux, eqCost_ret, Nat.forall_lt_succ_right, ih]
  split
  rw [ih]
  simp_all [Array.getElem?_eq_getElem]
  simp_all [Array.getElem?_eq_getElem (show s + n < T.size from Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrem s) fits), Array.getElem?_eq_getElem (show n < P.size from hrem)]
  simp_all [Array.getElem?_eq_getElem (show s + n < T.size from Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrem s) fits), Array.getElem?_eq_getElem (show n < P.size from hrem)]

/-- 位置 s で右からの照合が成功することと、完全一致は同値 -/
theorem matchRight_correct
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  (matchRight T P s fits).ret = .matched ↔
  MatchesAt T P s := by
  simp [matchRight, matchRightAux_matched_iff, MatchesAt, fits]

open Cslib.Algorithms.Lean in
/-- 先頭 rem 文字の照合で返した不一致位置とその右側の一致 -/
private theorem matchRightAux_mismatch
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  (rem : Nat) (hrem : rem ≤ P.size)
  {j : Nat} {c : Char}
  (h : (matchRightAux T P s fits rem hrem).ret = .mismatch j c) :
  j < rem ∧
  T[s + j]? = some c ∧
  P[j]? ≠ some c ∧
  ∀ k, j < k → k < rem → T[s + k]? = P[k]? := by
  induction rem
  simp [matchRightAux] at h
  simp [matchRightAux, TimeM.ret_bind, eqCost_ret] at h
  split at h
  grind [Array.getElem?_eq_getElem]
  grind [Array.getElem?_eq_getElem, TimeM.ret_pure]

/-- 右からの照合で返した不一致位置と、その右側の一致 -/
theorem matchRight_mismatch
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  {j : Nat} {c : Char}
  (h : (matchRight T P s fits).ret = .mismatch j c) :
  j < P.size ∧
  T[s + j]? = some c ∧
  P[j]? ≠ some c ∧
  ∀ k, j < k → k < P.size → T[s + k]? = P[k]? := by
  grind [matchRight, matchRightAux_mismatch]

open Cslib.Algorithms.Lean in
/-- 比較した文字数と、左に残した未比較の文字数の和は rem に等しい -/
private theorem matchRightAux_time_add
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  (rem : Nat) (hrem : rem ≤ P.size) :
  let r := matchRightAux T P s fits rem hrem
  r.time + r.ret.unchecked = rem := by
  induction rem
  rfl
  simp only [matchRightAux, TimeM.time_bind, TimeM.ret_bind, eqCost_time]
  split
  grind
  simp [RightResult.unchecked, Nat.add_comm]

/-- 右からの照合結果ごとの正確な文字比較回数 -/
theorem matchRight_time_eq
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  (matchRight T P s fits).time =
    P.size - (matchRight T P s fits).ret.unchecked := by
  grind [matchRight, matchRightAux_time_add]

/-- 右からの照合の文字比較回数はパターン長以下 -/
theorem matchRight_time_le
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size) :
  (matchRight T P s fits).time ≤ P.size := by
  grind [matchRight_time_eq]

/-- 不一致文字規則は少なくとも 1、最大で j + 1 だけ進む -/
theorem badCharShift_bounds
  (tab : BadCharTable) (j : Nat) (c : Char) :
  1 ≤ badCharShift tab j c ∧
  badCharShift tab j c ≤ j + 1 := by
  grind [badCharShift]

/-- 先頭 n 文字について、表の値は最右出現位置 + 1 (不在なら 0) -/
private theorem buildBadCharAux_correct
  (P : Array Char) (c : Char) (n : Nat) (hn : n ≤ P.size) :
  let r := (buildBadCharAux P n hn).getD c 0
  (∀ i, i < n → P[i]? = some c → i < r) ∧
  r ≤ n ∧
  (0 < r → P[r - 1]? = some c) := by
  induction n
  simp [buildBadCharAux]
  simp [buildBadCharAux, Std.HashMap.getD_insert]
  grind [Array.getElem?_eq_getElem]

/-- 表の値はパターン中の最右出現位置 + 1 (不在なら 0) -/
theorem buildBadChar_correct (P : Array Char) (c : Char) :
  let r := (buildBadChar P).getD c 0
  (∀ i, i < P.size → P[i]? = some c → i < r) ∧
  r ≤ P.size ∧
  (0 < r → P[r - 1]? = some c) := by
  apply buildBadCharAux_correct

/-- 表から 0 を得るのは、文字 c が　P に一度も現れないときに限る -/
theorem buildBadChar_eq_zero_iff (P : Array Char) (c : Char) :
  (buildBadChar P).getD c 0 = 0 ↔
  ∀ i, i < P.size → P[i]? ≠ some c := by
  grind [buildBadChar_correct]

/-- 移動量未満の d だけずらしても、不一致文字 c と重なる位置は一致しない -/
private theorem badCharShift_excludes
  (P : Array Char) (j : Nat) (c : Char)
  (hj : j < P.size) (hp : P[j]? ≠ some c)
  (d : Nat) (hd : d < badCharShift (buildBadChar P) j c) :
  d ≤ j ∧ P[j - d]? ≠ some c := by
  grind [badCharShift, buildBadChar_correct]


/-- 位置 s で不一致なら、s から次の候補の直前まで一致しない -/
theorem badCharShift_safe
  (T P : Array Char) (s : Nat) (fits : s + P.size ≤ T.size)
  {j : Nat} {c : Char}
  (h : (matchRight T P s fits).ret = .mismatch j c)
  {k : Nat} (hsk : s ≤ k)
  (hk : k < s + badCharShift (buildBadChar P) j c) :
  ¬ MatchesAt T P k := by
  obtain ⟨hj, ht, hp, _⟩ := matchRight_mismatch T P s fits h
  obtain hd : k - s < badCharShift (buildBadChar P) j c
  omega
  obtain ⟨hdj, hne⟩ := badCharShift_excludes P j c hj hp (k - s) (Nat.sub_lt_left_of_lt_add hsk hk)
  grind [MatchesAt]

/-- 不一致文字規則による移動後も探索の不変条件が成立する -/
theorem SearchInv.badCharStep
  {T P : Array Char} {s : Nat} (inv : SearchInv T P s)
  (fits : s + P.size ≤ T.size)
  {j : Nat} {c : Char}
  (h : (matchRight T P s fits).ret = .mismatch j c) :
  SearchInv T P (s + badCharShift (buildBadChar P) j c) := by
  exact fun k hk => (Nat.lt_or_ge k s).elim (inv k) (fun hsk => badCharShift_safe T P s fits h hsk hk)

open Cslib.Algorithms.Lean in
/-- 位置 s より前に一致がなく、残りの候補を調べるだけの fuel があれば
    不一致文字規則による探索は仕様を満たす -/
private theorem badCharAux_correct
  (T P : Array Char) (s fuel : Nat) (inv : SearchInv T P s)
  (enough : T.size + 1 ≤ s + fuel + P.size) :
  SearchSpec T P
    (badCharAux T P (buildBadChar P) s fuel).ret := by
  induction fuel generalizing s
  grind [badCharAux, SearchSpec, SearchInv, MatchesAt]
  rw [badCharAux]
  split
  simp only [TimeM.ret_bind]
  grind [TimeM.ret_pure, SearchSpec, matchRight_correct, SearchInv.badCharStep, badCharShift_bounds]
  grind [TimeM.ret_pure, SearchSpec, SearchInv, MatchesAt]

open Cslib.Algorithms.Lean in
/-- 簡略版 BM は最左の一致位置を返し、一致しないときは none を返す -/
theorem badChar_correct (T P : Array Char) :
  SearchSpec T P (badCharSearch T P).ret := by
  grind [badCharSearch, badCharAux_correct, SearchInv.zero, TimeM.ret_pure, SearchSpec, MatchesAt]

/-- 簡略版 BM と素朴探索の返す位置は等しい -/
theorem badChar_eq_naive (T P : Array Char) :
  (badCharSearch T P).ret = (naiveSearch T P).ret := by
  exact SearchSpec.unique (badChar_correct T P) (naive_correct T P)


open Cslib.Algorithms.Lean in
/-- 最大 fuel 回の照合での文字比較回数は fuel × パターン長以下 -/
private theorem badCharAux_time_le
  (T P : Array Char) (tab : BadCharTable) (s fuel : Nat) :
  (badCharAux T P tab s fuel).time ≤ fuel * P.size := by
  induction fuel generalizing s
  simp [badCharAux]
  rw [badCharAux, Nat.succ_mul]
  split
  simp only [TimeM.time_bind]
  grind [matchRight_time_le, TimeM.time_pure]
  simp [TimeM.time_pure]

/-- 簡略版 BM の文字比較回数は候補数とパターン長の積以下 -/
theorem badChar_time_le (T P : Array Char) :
  (badCharSearch T P).time ≤ (T.size + 1 - P.size) * P.size := by
  grind [badCharSearch, badCharAux_time_le, Cslib.Algorithms.Lean.TimeM.time_pure]


end BMS
