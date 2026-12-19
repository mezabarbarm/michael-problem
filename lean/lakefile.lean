import Lake
open Lake DSL

package michael where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib Michael

lean_lib BooleanValuedAnalysis where
  srcDir := "vendor/BVA"
