import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

namespace VerifiedZebra.ZebraSoundnessExtractor
theorem zebra_cancel_unit {R : Type} [CommRing R] (a b u : R)
    (hu : a * u = 1) (h : a * b = 0) : b = 0 := by
  have hmul : u * (a * b) = 0 := by rw [h, mul_zero]
  rw [← mul_assoc, mul_comm u a, hu, one_mul] at hmul
  exact hmul

theorem uniform_sum_trojan_cancellation_attack (y0 y1 Δ : ℤ) (hΔ : Δ ≠ 0) :
    (y0 + Δ) + (y1 - Δ) = y0 + y1 ∧ y0 + Δ ≠ y0 ∧ y1 - Δ ≠ y1 := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · intro h
    apply hΔ
    omega
  · intro h
    apply hΔ
    omega

theorem random_tau_catches_trojan_lane {R : Type} [CommRing R]
    (τ1 τ2 e0 e1 inv : R)
    (h1 : (1 - τ1) * e0 + τ1 * e1 = 0)
    (h2 : (1 - τ2) * e0 + τ2 * e1 = 0)
    (hinv : (τ1 - τ2) * inv = 1) : e0 = 0 ∧ e1 = 0 := by
  have hdiff : (τ1 - τ2) * (e1 - e0) = 0 := by
    have hsub : (1 - τ1) * e0 + τ1 * e1 - ((1 - τ2) * e0 + τ2 * e1) = 0 := by
      rw [h1, h2, sub_self]
    have hr : (1 - τ1) * e0 + τ1 * e1 - ((1 - τ2) * e0 + τ2 * e1) =
        (τ1 - τ2) * (e1 - e0) := by ring
    rw [← hr]; exact hsub
  have heq : e1 = e0 :=
    sub_eq_zero.mp (zebra_cancel_unit (τ1 - τ2) (e1 - e0) inv hinv hdiff)
  have he0 : e0 = 0 := by
    have h := h1
    rw [heq] at h
    have hr : (1 - τ1) * e0 + τ1 * e0 = e0 := by ring
    rw [← hr]; exact h
  exact ⟨he0, heq.trans he0⟩

def newtonCubic {R : Type} [CommRing R] (c0 c1 c2 c3 r0 x : R) : R :=
  c0 + c1 * (x - r0) + c2 * (x - r0) ^ 2 + c3 * (x - r0) ^ 3

theorem zebra_deg3_four_point_round_extractor {R : Type} [CommRing R]
    (c0 c1 c2 c3 r0 r1 r2 r3 : R) (u01 u02 u03 u12 u13 u23 : R)
    (h01 : (r1 - r0) * u01 = 1) (h02 : (r2 - r0) * u02 = 1)
    (h03 : (r3 - r0) * u03 = 1) (h12 : (r2 - r1) * u12 = 1)
    (h13 : (r3 - r1) * u13 = 1) (h23 : (r3 - r2) * u23 = 1)
    (p0 : newtonCubic c0 c1 c2 c3 r0 r0 = 0)
    (p1 : newtonCubic c0 c1 c2 c3 r0 r1 = 0)
    (p2 : newtonCubic c0 c1 c2 c3 r0 r2 = 0)
    (p3 : newtonCubic c0 c1 c2 c3 r0 r3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have hc0 : c0 = 0 := by
    have hr : newtonCubic c0 c1 c2 c3 r0 r0 = c0 := by unfold newtonCubic; ring
    rw [hr] at p0; exact p0
  have slice (ri ui : R) (hui : (ri - r0) * ui = 1)
      (pi : newtonCubic c0 c1 c2 c3 r0 ri = 0) :
      c1 + c2 * (ri - r0) + c3 * (ri - r0) ^ 2 = 0 := by
    have hraw : c1 * (ri - r0) + c2 * (ri - r0) ^ 2 + c3 * (ri - r0) ^ 3 = 0 := by
      simpa [newtonCubic, hc0] using pi
    have hfac : c1 * (ri - r0) + c2 * (ri - r0) ^ 2 + c3 * (ri - r0) ^ 3 =
        (ri - r0) * (c1 + c2 * (ri - r0) + c3 * (ri - r0) ^ 2) := by ring
    exact zebra_cancel_unit (ri - r0) _ ui hui (hfac ▸ hraw)
  have s1 := slice r1 u01 h01 p1
  have s2 := slice r2 u02 h02 p2
  have s3 := slice r3 u03 h03 p3
  have pair (a b : R) (ha : c1 + c2 * a + c3 * a ^ 2 = 0)
      (hb : c1 + c2 * b + c3 * b ^ 2 = 0) :
      (a - b) * (c2 + c3 * (a + b)) = 0 := by
    have hsub : (c1 + c2 * a + c3 * a ^ 2) - (c1 + c2 * b + c3 * b ^ 2) = 0 := by
      rw [ha, hb, sub_self]
    have hr : (c1 + c2 * a + c3 * a ^ 2) - (c1 + c2 * b + c3 * b ^ 2) =
        (a - b) * (c2 + c3 * (a + b)) := by ring
    rw [← hr]; exact hsub
  have t12 : (r1 - r2) * (c2 + c3 * ((r1 - r0) + (r2 - r0))) = 0 := by
    have hr : (r1 - r0) - (r2 - r0) = r1 - r2 := by ring
    simpa [hr] using pair (r1 - r0) (r2 - r0) s1 s2
  have t13 : (r1 - r3) * (c2 + c3 * ((r1 - r0) + (r3 - r0))) = 0 := by
    have hr : (r1 - r0) - (r3 - r0) = r1 - r3 := by ring
    simpa [hr] using pair (r1 - r0) (r3 - r0) s1 s3
  have hu12 : (r1 - r2) * (-u12) = 1 := by
    have : (r1 - r2) * (-u12) = (r2 - r1) * u12 := by ring
    rw [this]; exact h12
  have hu13 : (r1 - r3) * (-u13) = 1 := by
    have : (r1 - r3) * (-u13) = (r3 - r1) * u13 := by ring
    rw [this]; exact h13
  have k12 : c2 + c3 * ((r1 - r0) + (r2 - r0)) = 0 :=
    zebra_cancel_unit (r1 - r2) _ (-u12) hu12 t12
  have k13 : c2 + c3 * ((r1 - r0) + (r3 - r0)) = 0 :=
    zebra_cancel_unit (r1 - r3) _ (-u13) hu13 t13
  have hc3m : (r2 - r3) * c3 = 0 := by
    have hsub : (c2 + c3 * ((r1 - r0) + (r2 - r0))) -
        (c2 + c3 * ((r1 - r0) + (r3 - r0))) = 0 := by rw [k12, k13, sub_self]
    have hr : (c2 + c3 * ((r1 - r0) + (r2 - r0))) -
        (c2 + c3 * ((r1 - r0) + (r3 - r0))) = (r2 - r3) * c3 := by ring
    rw [← hr]; exact hsub
  have hu23 : (r2 - r3) * (-u23) = 1 := by
    have : (r2 - r3) * (-u23) = (r3 - r2) * u23 := by ring
    rw [this]; exact h23
  have hc3 : c3 = 0 := zebra_cancel_unit (r2 - r3) c3 (-u23) hu23 hc3m
  have hc2 : c2 = 0 := by simp [hc3] at k12; exact k12
  have hc1 : c1 = 0 := by simp [hc2, hc3] at s1; exact s1
  exact ⟨hc0, hc1, hc2, hc3⟩

theorem zebra_nonunit_ring_obstruction :
    ((1, 0) : ℤ × ℤ) ≠ 0 ∧ ((0, 1) : ℤ × ℤ) ≠ 0 ∧
      ((1, 0) : ℤ × ℤ) * ((0, 1) : ℤ × ℤ) = 0 ∧
      ¬ IsUnit ((0, 1) : ℤ × ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have hf := congrArg Prod.fst hb
    simp at hf

end VerifiedZebra.ZebraSoundnessExtractor
