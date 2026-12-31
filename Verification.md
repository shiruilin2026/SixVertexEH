# Verification record

The standalone project was tested with Lean 4.35.0 on macOS arm64. The first clean run used the existing Mathlib build cache. The author libraries and the pinned six-cycle dependency were rebuilt from their Lean sources. There were no errors or warnings in the final clean build.

## Evidence

| Check | Outcome |
| --- | --- |
| Manuscript | The downloaded [Hexagon v1 source](https://hexagonmath.org/src/2612.12049v1) matched the submitted TeX byte for byte. |
| Proof sources | All 40 original proof and diagnostic files matched the reviewed author archive byte for byte. The additional entry point is [SixVertexEH.lean](SixVertexEH.lean). |
| Upstream source | All 39 source files matched the recorded [hashes](upstream-sha256.json). |
| Statements | All 80 types matched before reduction. |
| Definitions | All 140 declarations and eight structure constructors passed. The bodies of `Viral` and `TraceCondition` agreed after reduction. |
| Examples | All 132 examples and three named helper proofs compiled. |
| Export | All 303 requested roots were present. Only `propext`, `Classical.choice` and `Quot.sound` appeared as axioms. |
| Replay | Lean’s default kernel accepted the exported declarations in an empty environment. |

The clean build reproduced the SHA-256 of the original author export, `2243bb929b88008e8f26370770bddd4e7a9446af559fb613e71d91de262c72b0`. Other platforms may serialize the declarations differently. The verifier checks the actual declarations and replays them in Lean.

## Scope

The mechanical checks cover the formal statements. The mathematical reading of the TeX remains a separate question. The independent sign-off process for the statements remains open. No release approval is implied.

See [the proof index](ProofIndex.md) for the manuscript correspondence and [the reproduction instructions](README.md#verify-from-a-checkout) to repeat these checks.
