import BMSModel

open Cslib.Algorithms.Lean
open BMS

#check TimeM.tick
#check TimeM.ret_bind
#check TimeM.time_bind

#eval eqCost 'A' 'A'
#eval eqCost 'A' 'B'

#eval (eqCost 'A' 'A').ret == true
#eval (eqCost 'A' 'B').ret == false
#eval (eqCost 'A' 'A').time == 1
#eval (eqCost 'A' 'B').time == 1
