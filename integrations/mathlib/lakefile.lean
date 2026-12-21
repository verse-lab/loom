import Lake
open Lake DSL

package LoomMathlib

require Loom from "../.."
require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "b19a33db3379b26e9dd8e640ee93c4f0548fca0a" -- v4.37.0

@[default_target]
lean_lib LoomMathlib where
  globs := #[Glob.andSubmodules `LoomMathlib]

@[test_driver]
lean_lib LoomMathlibTest where
  globs := #[Glob.submodules `LoomMathlibTest]
