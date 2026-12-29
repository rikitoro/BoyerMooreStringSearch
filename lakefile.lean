import Lake
open Lake DSL

package "BoyerMooreStringSearch" where
  version := v!"0.1.0"

require cslib from git
  "https://github.com/leanprover/cslib" @ "v4.37.1"

lean_lib BMSModel
lean_lib BMSChallenge

@[default_target]
lean_lib BMSProofs
