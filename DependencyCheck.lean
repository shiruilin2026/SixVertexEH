import AllResults
import Lean

/- Local diagnostic only. Find the next indexed results through intermediate helper declarations.
The origin of a constant is its actual module, regardless of the namespace it opens. -/
open Lean Elab Command

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots : List Name := [
    `SixVertexEH.thm_1_1,
    `SixVertexEH.thm_2_1,
    `SixVertexEH.lem_2_2,
    `SixVertexEH.thm_2_3,
    `SixVertexEH.lem_3_1,
    `SixVertexEH.lem_3_2,
    `SixVertexEH.lem_3_3,
    `SixVertexEH.lem_3_4,
    `SixVertexEH.lem_3_5,
    `SixVertexEH.lem_3_6,
    `SixVertexEH.thm_4_1,
    `SixVertexEH.lem_4_2,
    `SixVertexEH.lem_4_3,
    `SixVertexEH.lem_4_4,
    `SixVertexEH.lem_4_5,
    `SixVertexEH.lem_4_6,
    `SixVertexEH.lem_4_7,
    `SixVertexEH.lem_5_1,
    `SixVertexEH.cor_5_2,
    `SixVertexEH.thm_6_1,
    `SixVertexEH.lem_6_2,
    `SixVertexEH.lem_6_3,
    `SixVertexEH.thm_7_1,
    `SixVertexEH.lem_7_2,
    `SixVertexEH.lem_7_3,
    `SixVertexEH.lem_7_4,
    `SixVertexEH.thm_8_1,
    `SixVertexEH.lem_8_2,
    `SixVertexEH.lem_8_3,
    `SixVertexEH.thm_9_1,
    `SixVertexEH.thm_10_1,
    `SixVertexEH.lem_10_2,
    `SixVertexEH.lem_10_3,
    `SixVertexEH.lem_10_4,
    `SixVertexEH.lem_10_5,
    `SixVertexEH.thm_11_1,
    `SixVertexEH.lem_11_2,
    `SixVertexEH.thm_12_1,
    `SixVertexEH.lem_12_2,
    `SixVertexEH.lem_12_3,
    `SixVertexEH.cor_12_4,
    `SixVertexEH.lem_12_5,
    `SixVertexEH.thm_12_6,
    `SixVertexEH.lem_12_7,
    `SixVertexEH.lem_12_8,
    `SixVertexEH.thm_12_9,
    `SixVertexEH.lem_13_1,
    `SixVertexEH.lem_13_2,
    `SixVertexEH.lem_13_3,
    `SixVertexEH.thm_13_4,
    `SixVertexEH.lem_14_1,
    `SixVertexEH.thm_14_2,
    `SixVertexEH.lem_14_3,
    `SixVertexEH.prop_14_4,
    `SixVertexEH.thm_14_5,
    `SixVertexEH.cor_14_6,
    `SixVertexEH.lem_14_7,
    `SixVertexEH.lem_14_8,
    `SixVertexEH.thm_14_9,
    `SixVertexEH.lem_14_10,
    `SixVertexEH.lem_14_11,
    `SixVertexEH.cor_15_1,
    `SixVertexEH.lem_15_2,
    `SixVertexEH.lem_15_3,
    `SixVertexEH.thm_15_4,
    `SixVertexEH.thm_15_5,
    `SixVertexEH.lem_16_1,
    `SixVertexEH.thm_17_1,
    `SixVertexEH.lem_17_2,
    `SixVertexEH.lem_17_3,
    `SixVertexEH.prop_18_1,
    `SixVertexEH.lem_20_1,
    `SixVertexEH.prop_20_2,
    `SixVertexEH.thm_20_3,
    `SixVertexEH.prop_20_4,
    `SixVertexEH.bull_eh,
    `SixVertexEH.pentagon_eh,
    `SixVertexEH.pathFive_eh,
    `SixVertexEH.primeSixCases,
    `SixVertexEH.wordChoices]
  let own : List Name := [
    `ProofCommon,
    `ProofGraphs,
    `Joint,
    `Proof01,
    `Proof02,
    `Proof03,
    `Proof04,
    `Proof05,
    `Proof06,
    `Proof07,
    `Proof08,
    `Proof09,
    `Proof10,
    `Proof11,
    `Proof12,
    `Proof13,
    `Proof14,
    `Proof15,
    `Proof16,
    `Proof17,
    `Proof18,
    `Proof19,
    `Proof20,
    `Proof21,
    `Proof22,
    `Proof23,
    `Proof24,
    `Proof25,
    `Proof26,
    `Proof27,
    `Proof28,
    `Proof29,
    `Proof30,
    `AllResults]
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut edges : NameSet := {}
    let mut ext : NameSet := {}
    for _ in [:100000] do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if n != root && roots.contains n then
        edges := edges.insert n
        continue
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      if (`SixCycle : Name).isPrefixOf mod || (`ErdosHajnal : Name).isPrefixOf mod then
        ext := ext.insert mod
        continue
      if own.contains mod then
        let some info := env.find? n | throwError "missing constant {n}"
        for m in info.getUsedConstantsAsSet do
          todo := m :: todo
    unless todo.isEmpty do throwError "unfinished traversal {root}"
    let left := String.intercalate "," (edges.toList.map toString)
    let right := String.intercalate "," (ext.toList.map toString)
    logInfo m!"EDGE|{root}|{left}|{right}"
