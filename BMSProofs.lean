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


end BMS
