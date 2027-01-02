import Std.Data.HashMap

namespace BMS

/-- 各文字の最右添え字に 1 を足した値を格納
    未登録なら 0 -/
abbrev BadCharTable := Std.HashMap Char Nat

/-- P の先頭 n 文字から表を作る
    右側の文字で同じキーを上書き -/
def buildBadCharAux (P : Array Char) (n : Nat) (h : n ≤ P.size) :
  BadCharTable :=
  match n with
  | 0 => ∅
  | i + 1 =>
    have hi : i < P.size := h
    let tab := buildBadCharAux P i (by omega)
    tab.insert P[i] (i + 1)

def buildBadChar (P : Array Char) : BadCharTable :=
  buildBadCharAux P P.size (by omega)

/-- 不一致位置 j とその位置の本文文字 c から移動量を求める -/
def badCharShift (tab : BadCharTable) (j : Nat) (c : Char) : Nat :=
  max 1 (j + 1 - tab.getD c 0)

end BMS
