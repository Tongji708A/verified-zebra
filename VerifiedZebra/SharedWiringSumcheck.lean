import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedZebra.SharedWiringSumcheck

variable {R : Type} [CommRing R]

/-- One-bit multilinear equality gate `eq(t, x) = t x + (1 - t) (1 - x)`. -/
def eqBit (t x : R) : R :=
  t * x + (1 - t) * (1 - x)

/-- Boolean embedding of a length-2 index. -/
def bitOf (i : Fin 2) : R :=
  if i = 0 then 0 else 1

/-- Left-lane linear interpolant along a sumcheck round. -/
def laneLeft (x L0 L1 : R) : R :=
  (1 - x) * L0 + x * L1

/-- Right-lane linear interpolant along a sumcheck round. -/
def laneRight (x R0 R1 : R) : R :=
  (1 - x) * R0 + x * R1

/-- Degree-3 batch-prefix round polynomial for one shared wiring lane. -/
def batchRoundPoly (τ x L0 L1 R0 R1 : R) : R :=
  eqBit τ x * laneLeft x L0 L1 * laneRight x R0 R1

theorem eqBit_at_zero (t : R) : eqBit t 0 = 1 - t := by
  unfold eqBit
  ring

theorem eqBit_at_one (t : R) : eqBit t 1 = t := by
  unfold eqBit
  ring

theorem eqBit_boolean_kronecker :
    eqBit (0 : R) 0 = 1 ∧ eqBit (0 : R) 1 = 0 ∧
      eqBit (1 : R) 0 = 0 ∧ eqBit (1 : R) 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold eqBit <;> ring

theorem eqBit_sum_boolean (t : R) : eqBit t 0 + eqBit t 1 = 1 := by
  rw [eqBit_at_zero, eqBit_at_one]
  ring

theorem laneLeft_boolean (L0 L1 : R) :
    laneLeft 0 L0 L1 = L0 ∧ laneLeft 1 L0 L1 = L1 := by
  constructor <;> unfold laneLeft <;> ring

theorem laneRight_boolean (R0 R1 : R) :
    laneRight 0 R0 R1 = R0 ∧ laneRight 1 R0 R1 = R1 := by
  constructor <;> unfold laneRight <;> ring

theorem zebra_batch_round_deg3_identity (τ L0 L1 R0 R1 : R) :
    batchRoundPoly τ 0 L0 L1 R0 R1 + batchRoundPoly τ 1 L0 L1 R0 R1 =
      (1 - τ) * (L0 * R0) + τ * (L1 * R1) := by
  unfold batchRoundPoly
  rw [eqBit_at_zero, eqBit_at_one]
  rcases laneLeft_boolean L0 L1 with ⟨hL0, hL1⟩
  rcases laneRight_boolean R0 R1 with ⟨hR0, hR1⟩
  rw [hL0, hL1, hR0, hR1]
  ring

theorem eqBit_mul_sum (τ0 τ1 : R) :
    eqBit τ0 0 * eqBit τ1 0 + eqBit τ0 0 * eqBit τ1 1 +
        eqBit τ0 1 * eqBit τ1 0 + eqBit τ0 1 * eqBit τ1 1 =
      (eqBit τ0 0 + eqBit τ0 1) * (eqBit τ1 0 + eqBit τ1 1) := by
  ring

theorem zebra_two_bit_eq_factor (τ0 τ1 : R) :
    eqBit τ0 0 * eqBit τ1 0 + eqBit τ0 0 * eqBit τ1 1 +
        eqBit τ0 1 * eqBit τ1 0 + eqBit τ0 1 * eqBit τ1 1 = 1 := by
  rw [eqBit_mul_sum, eqBit_sum_boolean, eqBit_sum_boolean, one_mul]

/-- The boolean square `{0, 1}²`, written as an inserted finset. -/
def boolSquare : Finset (Fin 2 × Fin 2) :=
  insert (0, 0) (insert (0, 1) (insert (1, 0) (insert (1, 1) ∅)))

lemma sum_boolSquare (f : Fin 2 → Fin 2 → R) :
    (∑ p ∈ boolSquare, f p.1 p.2) = f 0 0 + f 0 1 + f 1 0 + f 1 1 := by
  unfold boolSquare
  have h11 : (1, 1) ∉ (∅ : Finset (Fin 2 × Fin 2)) := by simp
  have h10 : (1, 0) ∉ insert (1, 1) (∅ : Finset (Fin 2 × Fin 2)) := by simp
  have h01 : (0, 1) ∉ insert (1, 0) (insert (1, 1) (∅ : Finset (Fin 2 × Fin 2))) := by simp
  have h00 :
      (0, 0) ∉ insert (0, 1) (insert (1, 0) (insert (1, 1) (∅ : Finset (Fin 2 × Fin 2)))) := by
    simp
  rw [Finset.sum_insert h00, Finset.sum_insert h01, Finset.sum_insert h10,
    Finset.sum_insert h11, Finset.sum_empty]
  ring

theorem zebra_two_bit_eq_finset (τ0 τ1 : R) :
    (∑ p ∈ boolSquare, eqBit τ0 (bitOf p.1) * eqBit τ1 (bitOf p.2)) = 1 := by
  rw [sum_boolSquare (fun a b => eqBit τ0 (bitOf a) * eqBit τ1 (bitOf b))]
  simp only [bitOf, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  exact zebra_two_bit_eq_factor τ0 τ1

end VerifiedZebra.SharedWiringSumcheck
