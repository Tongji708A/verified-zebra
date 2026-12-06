import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedZebra.SIMDBatchedCircuit

variable {B : ℕ} {R : Type} [CommRing R]

def eqLane (b1 b2 : Fin B) : R :=
  if b1 = b2 then 1 else 0

lemma mul_sum_lane {α : Type} (s : Finset α) (a : R) (f : α → R) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

lemma sum_sum_comm {α β : Type} (s : Finset α) (t : Finset β) (f : α → β → R) :
    (∑ a ∈ s, ∑ c ∈ t, f a c) = ∑ c ∈ t, ∑ a ∈ s, f a c := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.sum_empty, Finset.sum_const_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [← Finset.sum_insert (f := fun a' => f a' c) ha]

lemma sum_eqLane_right (b : Fin B) (f : Fin B → R) :
    (∑ j : Fin B, eqLane b j * f j) = f b := by
  have hs : (∑ j : Fin B, eqLane b j * f j) = eqLane b b * f b := by
    refine Finset.sum_eq_single b ?_ ?_
    · intro j _ hj
      rw [eqLane, if_neg (fun h : b = j => hj h.symm), zero_mul]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hs, eqLane, if_pos rfl, one_mul]

theorem simd_diagonal_triple_collapse (F : Fin B → Fin B → Fin B → R) :
    (∑ b : Fin B, ∑ bx : Fin B, ∑ by_ : Fin B,
        eqLane b bx * (eqLane b by_ * F b bx by_)) =
      ∑ b : Fin B, F b b b := by
  refine Finset.sum_congr rfl ?_
  intro b _
  have hscale :
      ∀ bx, (∑ by_ : Fin B, eqLane b bx * (eqLane b by_ * F b bx by_)) =
        eqLane b bx * F b bx b := by
    intro bx
    rw [← mul_sum_lane]
    exact congrArg (fun t => eqLane b bx * t) (sum_eqLane_right b (fun by_ => F b bx by_))
  have hdiag :
      (∑ bx : Fin B, ∑ by_ : Fin B, eqLane b bx * (eqLane b by_ * F b bx by_)) =
        ∑ bx : Fin B, eqLane b bx * F b bx b := by
    refine Finset.sum_congr rfl ?_
    intro bx _
    exact hscale bx
  rw [hdiag]
  exact sum_eqLane_right b (fun bx => F b bx b)

def laneWireW : Fin 2 → ℤ := fun b => if b = 0 then 1 else 0

def laneWireU : Fin 2 → ℤ := fun b => if b = 0 then 0 else 1

theorem missing_lane_guard_cross_talk_witness :
    (∑ b : Fin 2, laneWireW b) * (∑ b : Fin 2, laneWireU b) ≠
      ∑ b : Fin 2, laneWireW b * laneWireU b := by
  decide

theorem simd_shared_wiring_factor {G : ℕ}
    (wt : Fin B → R) (W_single : Fin G → Fin G → R)
    (V : Fin B → Fin G → R) (g : Fin G) :
    (∑ b : Fin B, wt b * (∑ x : Fin G, W_single g x * V b x)) =
      ∑ x : Fin G, W_single g x * (∑ b : Fin B, wt b * V b x) := by
  have hpull :
      (∑ b : Fin B, wt b * (∑ x : Fin G, W_single g x * V b x)) =
        ∑ b : Fin B, ∑ x : Fin G, wt b * (W_single g x * V b x) := by
    refine Finset.sum_congr rfl ?_
    intro b _
    exact mul_sum_lane Finset.univ (wt b) (fun x => W_single g x * V b x)
  rw [hpull, sum_sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  have hcomm :
      (∑ b : Fin B, wt b * (W_single g x * V b x)) =
        ∑ b : Fin B, W_single g x * (wt b * V b x) := by
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  rw [hcomm, ← mul_sum_lane]

lemma nat_le_mul_left (k b : ℕ) (hb : 1 ≤ b) : k ≤ b * k := by
  rw [show b = (b - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  exact Nat.le_add_left k ((b - 1) * k)

lemma nat_lt_mul_left (k b : ℕ) (hk : 1 ≤ k) (hb : 2 ≤ b) : k < b * k := by
  have hmul : k ≤ (b - 1) * k := nat_le_mul_left k (b - 1) (by omega)
  have hone : 1 ≤ (b - 1) * k := by omega
  rw [show b = (b - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem simd_amortized_wiring_cost {C : ℕ} (hB : 2 ≤ B) (hC : 2 ≤ C) :
    C + B ≤ B * C ∧ (3 ≤ C → C + B < B * C) := by
  have hmul : B * C = B * (C - 2) + B * 2 := by
    conv_lhs => rw [show C = (C - 2) + 2 by omega]
    rw [Nat.mul_add]
  have htail : B + 2 ≤ B * 2 := by rw [Nat.mul_two]; omega
  have hhead : C - 2 ≤ B * (C - 2) := nat_le_mul_left (C - 2) B (by omega)
  have hre : C + B = (C - 2) + (B + 2) := by omega
  refine ⟨?_, ?_⟩
  · rw [hre, hmul]; exact Nat.add_le_add hhead htail
  · intro hC3
    rw [hre, hmul]
    exact Nat.add_lt_add_of_lt_of_le (nat_lt_mul_left (C - 2) B (by omega) hB) htail

end VerifiedZebra.SIMDBatchedCircuit
