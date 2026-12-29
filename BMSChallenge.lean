import BMSModel

-- 課題側の定理文
namespace BMS

theorem eqCost_ret (a b : Char) :
  (eqCost a b).ret = true ↔ a = b := by
  sorry

theorem eqCost_time (a b : Char) :
  (eqCost a b).time = 1 := by
  sorry


end BMS
