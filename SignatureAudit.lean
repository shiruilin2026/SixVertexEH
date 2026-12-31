import StatementCheck
import Lean

/- Only this diagnostic file uses metaprogramming. The proofs do not import it. -/
open Lean Elab Command Meta

run_cmd liftTermElabM do
  let ns : List Name := [
    `thm_1_1,
    `thm_2_1,
    `lem_2_2,
    `thm_2_3,
    `lem_3_1,
    `lem_3_2,
    `lem_3_3,
    `lem_3_4,
    `lem_3_5,
    `lem_3_6,
    `thm_4_1,
    `lem_4_2,
    `lem_4_3,
    `lem_4_4,
    `lem_4_5,
    `lem_4_6,
    `lem_4_7,
    `lem_5_1,
    `cor_5_2,
    `thm_6_1,
    `lem_6_2,
    `lem_6_3,
    `thm_7_1,
    `lem_7_2,
    `lem_7_3,
    `lem_7_4,
    `thm_8_1,
    `lem_8_2,
    `lem_8_3,
    `thm_9_1,
    `thm_10_1,
    `lem_10_2,
    `lem_10_3,
    `lem_10_4,
    `lem_10_5,
    `thm_11_1,
    `lem_11_2,
    `thm_12_1,
    `lem_12_2,
    `lem_12_3,
    `cor_12_4,
    `lem_12_5,
    `thm_12_6,
    `lem_12_7,
    `lem_12_8,
    `thm_12_9,
    `lem_13_1,
    `lem_13_2,
    `lem_13_3,
    `thm_13_4,
    `lem_14_1,
    `thm_14_2,
    `lem_14_3,
    `prop_14_4,
    `thm_14_5,
    `cor_14_6,
    `lem_14_7,
    `lem_14_8,
    `thm_14_9,
    `lem_14_10,
    `lem_14_11,
    `cor_15_1,
    `lem_15_2,
    `lem_15_3,
    `thm_15_4,
    `thm_15_5,
    `lem_16_1,
    `thm_17_1,
    `lem_17_2,
    `lem_17_3,
    `prop_18_1,
    `lem_20_1,
    `prop_20_2,
    `thm_20_3,
    `prop_20_4,
    `bull_eh,
    `pentagon_eh,
    `pathFive_eh,
    `primeSixCases,
    `wordChoices]
  let mut same : Nat := 0
  for n in ns do
    let p ← getConstInfo (`SixVertexEH ++ n)
    let q ← getConstInfo (`SixVertexEH.OriginalStatements ++ n)
    if p.type == q.type then
      same := same + 1
    else
      unless ← isDefEq p.type q.type do
        throwError "Different type for {n}\n{p.type}\n{q.type}"
      logInfo m!"Equal after reduction {n}"
  logInfo m!"Verified {ns.length} theorem types. {same} match before reduction."
