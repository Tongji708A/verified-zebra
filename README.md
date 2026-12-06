# Verified Zebra Verifiable Hardware ASICs & CMT Batching in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zebra/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zebra/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Verifiable ASICs* by Riad S. Wahby, Max Howald, Siddharth Garg, Abhi Shelat, and Michael Walfish (IEEE S&P 2016, pp. 759–778), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Zebra** (38 machine-checked declarations across 4 modules, kernel trust level 0):

- **SIMD Wiring Factorization (`SIMDBatchedCircuit.lean`, `SharedWiringSumcheck.lean`)**: Formalizes `B` parallel executions of a circuit `C`, proving `W_batch((b, g), (b_x, x), (b_y, y)) = eq_bool(b, b_x) · eq_bool(b, b_y) · W_single(g, x, y)` — reducing verifier wiring cost from `O(B · |C|)` to `O(|C| + log B)`!
- **Hardware Systolic Layer Invariant (`StreamingLayerPipeline.lean`)**: Proves layer-local inductive reduction from output claim `V_0(r_0)` to input claim `V_d(r_d)` storing only two adjacent layers at a time.
- **Degree-3 Batch-Index Round Algebra (`SharedWiringSumcheck.lean`)**: Proves exact univariate round polynomial decomposition across batch-prefix variables.
- **Soundness Extractors (`ZebraSoundnessExtractor.lean`)**: Exhibits cross-instance cancellation `e_0 + e_1 = 0` if batch instances are summed with `1` instead of random `eq(τ_batch, b)`, and proves 2-challenge / 3-challenge extraction.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Executing `B = 2^b` identical circuit instances via shared wiring predicates `add(g, x, y)` independent of batch index | `mul_sum_lane`, `sum_sum_comm`, `sum_eqLane_right`, `simd_diagonal_triple_collapse`, `missing_lane_guard_cross_talk_witness`, `simd_shared_wiring_factor`, `nat_le_mul_left`, `nat_lt_mul_left`, `simd_amortized_wiring_cost` | [`SIMDBatchedCircuit.lean`](VerifiedZebra/SIMDBatchedCircuit.lean) |
| Factoring batch-index multilinear extension `eq(τ_batch, β)` out of per-layer wiring evaluation `O(|C|)` vs `O(B · |C|)` | `eqBit_at_zero`, `eqBit_at_one`, `eqBit_boolean_kronecker`, `eqBit_sum_boolean`, `laneLeft_boolean`, `laneRight_boolean`, `zebra_batch_round_deg3_identity`, `eqBit_mul_sum`, `zebra_two_bit_eq_factor`, `sum_boolSquare`, `zebra_two_bit_eq_finset` | [`SharedWiringSumcheck.lean`](VerifiedZebra/SharedWiringSumcheck.lean) |
| Hardware systolic layer-by-layer GKR reduction keeping single-layer wire state in SRAM | `window_holds_two_layers`, `two_layer_systolic_chain`, `two_layer_pointwise`, `three_layer_systolic_chain`, `advance_still_two`, `advance_head_is_step`, `sram_two_layer_memory_saving`, `sram_window_beats_full_trace`, `streamed_pairs_match_nest`, `mux_add_at_zero`, `mux_mul_at_one`, `mux_add_mul_gate_eval`, `mux_expand` | [`StreamingLayerPipeline.lean`](VerifiedZebra/StreamingLayerPipeline.lean) |
| Cross-instance error cancellation counterexample under fixed weights and division-free 3-point round extractors | `zebra_cancel_unit`, `uniform_sum_trojan_cancellation_attack`, `random_tau_catches_trojan_lane`, `zebra_deg3_four_point_round_extractor`, `zebra_nonunit_ring_obstruction` | [`ZebraSoundnessExtractor.lean`](VerifiedZebra/ZebraSoundnessExtractor.lean) |

Total machine-checked declarations audited: **38** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Cross-Batch Fault Cancellation Under Unweighted Instance Summation ([`ZebraSoundnessExtractor.lean`](VerifiedZebra/ZebraSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If a hardware prover batches `B` circuit runs by checking `∑_{b < B} out_b` with uniform weights, a faulty/Trojan ASIC can over-compute instance `0` by `+Δ` and under-compute instance `1` by `-Δ`, passing the batch sum!
   - **Our Solution**: We formalize both this `+Δ / -Δ` Trojan cancellation witness and prove that random multilinear weighting `eq(τ_batch, b)` isolates any corrupt batch lane via division-free extraction.
2. **Cross-Lane Wire Leakage If `b = b_x = b_y` Guard Is Omitted ([`SIMDBatchedCircuit.lean`](VerifiedZebra/SIMDBatchedCircuit.lean))**:
   - **Open Problem During Verification**: Omitting `eq(b, b_x) · eq(b, b_y)` mixes wires across distinct batch jobs.
   - **Our Solution**: We prove exact diagonal isolation reducing the `B^3` triple sum over batch indices to a single `B`-term lane sum.

## Scope

This repository mechanizes SIMD wiring factorization, `O(|C| + log B)` verifier work savings, systolic layer-by-layer GKR reduction, and Trojan cross-batch soundness extractors of Zebra. Physical ASIC synthesis and finite-field probability tail bounds remain external.

## Axiom Audit

[`VerifiedZebra/Audit/Axioms.lean`](VerifiedZebra/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZebra/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zebra,
  author       = {Xu, Hao},
  title        = {{Verified Zebra}: A {Lean~4} Formalization of {SIMD} Batched {CMT}/{GKR} Sumcheck, Data-Parallel Multiplexing, and Hardware-Friendly Proving},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zebra}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Verifiable ASICs* by Riad S. Wahby, Max Howald, Siddharth Garg, Abhi Shelat, and Michael Walfish (IEEE S&P 2016, pp. 759–778). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
