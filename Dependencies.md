# How the proofs depend on one another

The table follows the declarations that Lean actually used. A row lists the first indexed results reached through the proof’s helper lemmas. The search follows both types and proof terms, stopping at another indexed result or the first module of the pinned six-cycle dependency. Standard Lean and Mathlib dependencies are omitted. A dash means no such dependency was found.

## Main results

* [1.1](Proof27.lean#L1107) uses 56 other indexed results. The proof uses the pinned six-cycle dependency.
* [20.3](Proof27.lean#L1090) uses a separate proof through helper lemmas. The proof uses the pinned six-cycle dependency.
* [20.4](Proof30.lean#L1067) uses a separate proof through helper lemmas. The proof uses no modules from the pinned six-cycle dependency.

## Six-cycle dependency

These proofs call the six-cycle construction directly or through unindexed helper lemmas.

[1.1](Proof27.lean#L1107), [17.1](Proof27.lean#L837), [17.2](Proof27.lean#L954), [17.3](Proof27.lean#L1062), [18.1](Proof28.lean#L924), [20.1](Proof29.lean#L649), [20.2](Proof27.lean#L1078), [20.3](Proof27.lean#L1090), [wordChoices](Proof29.lean#L154)

Theorem 1.1 and Theorem 17.1 both use the helper `jointWitnessTest`. Theorem 20.3 and Proposition 20.2 both specialize the word construction. This explains why those pairs can share substantial mathematics without an edge between the indexed names.

## All results

| Result | Next indexed results | First six-cycle modules |
| --- | --- | --- |
| [1.1](Proof27.lean#L1107) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [3.3](Proof01.lean#L1052), [3.5](Proof01.lean#L1604), [3.6](Proof01.lean#L1764), [6.1](Proof08.lean#L1240), [7.1](Proof10.lean#L456), [8.1](Proof08.lean#L212), [9.1](Proof07.lean#L557), [10.1](Proof13.lean#L667), [11.1](Proof12.lean#L234), [12.1](Proof26.lean#L821), [bull_eh](Proof02.lean#L1134), [pentagon_eh](Proof02.lean#L996), [pathFive_eh](Proof05.lean#L1090), [primeSixCases](Joint.lean#L1647) | `ErdosHajnal.Rotation`, `SixCycle.AllowedPairs`, `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.ColouredGraph`, `SixCycle.Decoder`, `SixCycle.Degree`, `SixCycle.Graph`, `SixCycle.Labels`, `SixCycle.Main`, `SixCycle.Parameters`, `SixCycle.Sampling`, `SixCycle.Verification` |
| [2.1](Joint.lean#L247) | — | — |
| [2.2](Joint.lean#L478) | — | — |
| [2.3](Proof05.lean#L1094) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [bull_eh](Proof02.lean#L1134), [pentagon_eh](Proof02.lean#L996), [pathFive_eh](Proof05.lean#L1090) | — |
| [3.1](Proof01.lean#L316) | — | — |
| [3.2](Proof01.lean#L758) | [3.1](Proof01.lean#L316) | — |
| [3.3](Proof01.lean#L1052) | [3.2](Proof01.lean#L758) | — |
| [3.4](Proof01.lean#L1376) | — | — |
| [3.5](Proof01.lean#L1604) | [3.4](Proof01.lean#L1376) | — |
| [3.6](Proof01.lean#L1764) | — | — |
| [4.1](Proof05.lean#L1077) | [3.3](Proof01.lean#L1052), [3.5](Proof01.lean#L1604), [3.6](Proof01.lean#L1764), [4.6](Proof05.lean#L102), [4.7](Proof05.lean#L257) | — |
| [4.2](Proof03.lean#L1099) | [3.4](Proof01.lean#L1376) | — |
| [4.3](Proof03.lean#L348) | — | — |
| [4.4](Proof04.lean#L540) | [3.5](Proof01.lean#L1604), [4.2](Proof03.lean#L1099), [4.3](Proof03.lean#L348) | — |
| [4.5](Proof02.lean#L623) | — | — |
| [4.6](Proof05.lean#L102) | [3.1](Proof01.lean#L316), [3.5](Proof01.lean#L1604), [3.6](Proof01.lean#L1764), [4.4](Proof04.lean#L540), [4.5](Proof02.lean#L623) | — |
| [4.7](Proof05.lean#L257) | — | — |
| [5.1](Proof02.lean#L455) | — | — |
| [5.2](Proof05.lean#L1099) | [2.3](Proof05.lean#L1094), [3.3](Proof01.lean#L1052), [3.5](Proof01.lean#L1604), [3.6](Proof01.lean#L1764) | — |
| [6.1](Proof08.lean#L1240) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [4.1](Proof05.lean#L1077), [6.2](Proof08.lean#L352), [6.3](Proof08.lean#L806), [pentagon_eh](Proof02.lean#L996) | — |
| [6.2](Proof08.lean#L352) | — | — |
| [6.3](Proof08.lean#L806) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [pentagon_eh](Proof02.lean#L996) | — |
| [7.1](Proof10.lean#L456) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [4.1](Proof05.lean#L1077), [7.3](Proof09.lean#L668), [pentagon_eh](Proof02.lean#L996) | — |
| [7.2](Proof07.lean#L379) | [2.2](Joint.lean#L478) | — |
| [7.3](Proof09.lean#L668) | — | — |
| [7.4](Proof09.lean#L1186) | [2.2](Joint.lean#L478), [7.3](Proof09.lean#L668) | — |
| [8.1](Proof08.lean#L212) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [4.1](Proof05.lean#L1077), [8.2](Proof07.lean#L1134), [8.3](Proof07.lean#L795) | — |
| [8.2](Proof07.lean#L1134) | — | — |
| [8.3](Proof07.lean#L795) | — | — |
| [9.1](Proof07.lean#L557) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [4.1](Proof05.lean#L1077) | — |
| [10.1](Proof13.lean#L667) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [10.4](Proof13.lean#L663), [10.5](Proof05.lean#L1212) | — |
| [10.2](Proof13.lean#L643) | — | — |
| [10.3](Proof12.lean#L659) | — | — |
| [10.4](Proof13.lean#L663) | [10.2](Proof13.lean#L643) | — |
| [10.5](Proof05.lean#L1212) | [3.1](Proof01.lean#L316), [3.3](Proof01.lean#L1052), [3.5](Proof01.lean#L1604), [3.6](Proof01.lean#L1764), [4.5](Proof02.lean#L623), [4.7](Proof05.lean#L257) | — |
| [11.1](Proof12.lean#L234) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [2.3](Proof05.lean#L1094), [4.1](Proof05.lean#L1077), [7.3](Proof09.lean#L668) | — |
| [11.2](Proof10.lean#L647) | [2.2](Joint.lean#L478), [7.3](Proof09.lean#L668) | — |
| [12.1](Proof26.lean#L821) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [3.3](Proof01.lean#L1052), [7.1](Proof10.lean#L456), [15.5](Proof26.lean#L12) | — |
| [12.2](Proof14.lean#L884) | — | — |
| [12.3](Proof13.lean#L1065) | — | — |
| [12.4](Proof14.lean#L1134) | [12.2](Proof14.lean#L884), [12.3](Proof13.lean#L1065) | — |
| [12.5](Proof15.lean#L231) | [12.3](Proof13.lean#L1065), [12.4](Proof14.lean#L1134) | — |
| [12.6](Proof15.lean#L765) | [12.5](Proof15.lean#L231) | — |
| [12.7](Proof15.lean#L1021) | — | — |
| [12.8](Proof17.lean#L808) | — | — |
| [12.9](Proof18.lean#L36) | [12.2](Proof14.lean#L884), [12.3](Proof13.lean#L1065), [12.4](Proof14.lean#L1134), [12.6](Proof15.lean#L765), [12.8](Proof17.lean#L808) | — |
| [13.1](Proof18.lean#L257) | — | — |
| [13.2](Proof18.lean#L1090) | — | — |
| [13.3](Proof18.lean#L529) | — | — |
| [13.4](Proof19.lean#L242) | [12.4](Proof14.lean#L1134), [12.9](Proof18.lean#L36) | — |
| [14.1](Proof19.lean#L951) | — | — |
| [14.2](Proof24.lean#L911) | [13.4](Proof19.lean#L242), [14.6](Proof21.lean#L274), [14.10](Proof23.lean#L1017) | — |
| [14.3](Proof20.lean#L107) | — | — |
| [14.4](Proof20.lean#L245) | [14.3](Proof20.lean#L107) | — |
| [14.5](Proof20.lean#L1032) | [14.4](Proof20.lean#L245) | — |
| [14.6](Proof21.lean#L274) | [14.5](Proof20.lean#L1032) | — |
| [14.7](Proof21.lean#L662) | [14.3](Proof20.lean#L107), [14.4](Proof20.lean#L245) | — |
| [14.8](Proof21.lean#L844) | — | — |
| [14.9](Proof22.lean#L707) | — | — |
| [14.10](Proof23.lean#L1017) | [14.7](Proof21.lean#L662), [14.9](Proof22.lean#L707) | — |
| [14.11](Proof24.lean#L505) | — | — |
| [15.1](Proof24.lean#L1071) | [13.3](Proof18.lean#L529), [13.4](Proof19.lean#L242), [14.1](Proof19.lean#L951), [14.2](Proof24.lean#L911) | — |
| [15.2](Proof25.lean#L155) | — | — |
| [15.3](Proof25.lean#L484) | — | — |
| [15.4](Proof25.lean#L1155) | [3.1](Proof01.lean#L316), [15.1](Proof24.lean#L1071) | — |
| [15.5](Proof26.lean#L12) | [15.4](Proof25.lean#L1155) | — |
| [16.1](Proof26.lean#L810) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [7.1](Proof10.lean#L456), [15.5](Proof26.lean#L12) | — |
| [17.1](Proof27.lean#L837) | — | `ErdosHajnal.Rotation`, `SixCycle.AllowedPairs`, `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.ColouredGraph`, `SixCycle.Decoder`, `SixCycle.Degree`, `SixCycle.Graph`, `SixCycle.Labels`, `SixCycle.Main`, `SixCycle.Parameters`, `SixCycle.Sampling`, `SixCycle.Verification` |
| [17.2](Proof27.lean#L954) | — | `ErdosHajnal.Rotation`, `SixCycle.Labels` |
| [17.3](Proof27.lean#L1062) | — | `SixCycle.Labels` |
| [18.1](Proof28.lean#L924) | [17.2](Proof27.lean#L954), [17.3](Proof27.lean#L1062) | `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.Degree`, `SixCycle.Graph`, `SixCycle.Labels`, `SixCycle.Verification` |
| [20.1](Proof29.lean#L649) | — | `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.Decoder`, `SixCycle.Degree`, `SixCycle.Deletion`, `SixCycle.Distances`, `SixCycle.Entropy`, `SixCycle.Graph`, `SixCycle.Hits`, `SixCycle.Lists`, `SixCycle.Parameters` |
| [20.2](Proof27.lean#L1078) | — | `ErdosHajnal.Rotation`, `SixCycle.AllowedPairs`, `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.ColouredGraph`, `SixCycle.Decoder`, `SixCycle.Degree`, `SixCycle.Graph`, `SixCycle.Labels`, `SixCycle.Main`, `SixCycle.Parameters`, `SixCycle.Sampling`, `SixCycle.Verification` |
| [20.3](Proof27.lean#L1090) | — | `ErdosHajnal.Rotation`, `SixCycle.AllowedPairs`, `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.ColouredGraph`, `SixCycle.Decoder`, `SixCycle.Degree`, `SixCycle.Graph`, `SixCycle.Labels`, `SixCycle.Main`, `SixCycle.Parameters`, `SixCycle.Sampling`, `SixCycle.Verification` |
| [20.4](Proof30.lean#L1067) | — | — |
| [bull_eh](Proof02.lean#L1134) | [2.1](Joint.lean#L247), [2.2](Joint.lean#L478), [3.3](Proof01.lean#L1052), [3.5](Proof01.lean#L1604), [3.6](Proof01.lean#L1764) | — |
| [pentagon_eh](Proof02.lean#L996) | [3.1](Proof01.lean#L316) | — |
| [pathFive_eh](Proof05.lean#L1090) | [2.2](Joint.lean#L478), [4.1](Proof05.lean#L1077) | — |
| [primeSixCases](Joint.lean#L1647) | — | — |
| [wordChoices](Proof29.lean#L154) | — | `SixCycle.AllowedPairs`, `SixCycle.Alphabet`, `SixCycle.Blocks`, `SixCycle.ColouredGraph`, `SixCycle.Decoder`, `SixCycle.Degree`, `SixCycle.Graph`, `SixCycle.Lists`, `SixCycle.Main`, `SixCycle.Parameters` |
