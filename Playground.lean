import BMSModel

open Cslib.Algorithms.Lean
open BMS

#check TimeM.tick
#check TimeM.ret_bind
#check TimeM.time_bind

#eval eqCost 'A' 'A'
#eval eqCost 'A' 'B'

#guard (eqCost 'A' 'A').ret == true
#guard (eqCost 'A' 'B').ret == false
#guard (eqCost 'A' 'A').time == 1
#guard (eqCost 'A' 'B').time == 1
