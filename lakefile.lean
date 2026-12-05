import Lake

open System Lake DSL

package lecture where version := v!"0.1.0"

require mathlib from "../TEST/mathlib4_local"

lean_lib Lecture

@[default_target] lean_exe lecture where root := `Main
