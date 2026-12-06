import Mathlib.Tactic.Ring

namespace VerifiedZebra.StreamingLayerPipeline

variable {W : ℕ} {R : Type}

/-- Hardware transition: the next layer is `spec` applied to the previous layer. -/
def stepLayer (spec : (Fin W → R) → (Fin W → R)) (prev : Fin W → R) : Fin W → R :=
  spec prev

/-- On-chip window. Zebra holds the current layer and the layer just checked. -/
def systolicWindow (cur prev : Fin W → R) : List (Fin W → R) :=
  [cur, prev]

/-- Wires resident in SRAM for one streamed pair. -/
def windowWireCount : ℕ :=
  2 * W

/-- Wires if all `d` layers of width `W` were stored together. -/
def fullTraceWireCount (d : ℕ) : ℕ :=
  d * W

theorem window_holds_two_layers (cur prev : Fin W → R) :
    (systolicWindow cur prev).length = 2 := by
  simp [systolicWindow]

/-- `L0 ← L1` followed by `L1 ← L2` is the end-to-end step `L0 ← L2`. -/
theorem two_layer_systolic_chain
    (step1 step2 : (Fin W → R) → (Fin W → R))
    (L0 L1 L2 : Fin W → R) (g : Fin W)
    (h01 : L0 = stepLayer step1 L1) (h12 : L1 = stepLayer step2 L2) :
    L0 g = stepLayer step1 (stepLayer step2 L2) g := by
  rw [h01, h12]

theorem two_layer_pointwise
    (step1 step2 : (Fin W → R) → (Fin W → R))
    (L0 L1 L2 : Fin W → R)
    (h01 : L0 = stepLayer step1 L1) (h12 : L1 = stepLayer step2 L2) :
    L0 = stepLayer step1 (stepLayer step2 L2) := by
  rw [h01, h12]

/-- Three streamed pair-checks compose: `L0 = s1 (s2 (s3 L3))`. -/
theorem three_layer_systolic_chain
    (s1 s2 s3 : (Fin W → R) → (Fin W → R))
    (L0 L1 L2 L3 : Fin W → R) (g : Fin W)
    (h01 : L0 = stepLayer s1 L1) (h12 : L1 = stepLayer s2 L2)
    (h23 : L2 = stepLayer s3 L3) :
    L0 g = stepLayer s1 (stepLayer s2 (stepLayer s3 L3)) g := by
  rw [h01, h12, h23]

/-- Slide forward: the new window is `(spec cur, cur)`, and the oldest layer is gone. -/
def advanceWindow (spec : (Fin W → R) → (Fin W → R)) (cur : Fin W → R) :
    List (Fin W → R) :=
  systolicWindow (stepLayer spec cur) cur

theorem advance_still_two (spec : (Fin W → R) → (Fin W → R)) (cur : Fin W → R) :
    (advanceWindow spec cur).length = 2 := by
  simp [advanceWindow, systolicWindow]

theorem advance_head_is_step (spec : (Fin W → R) → (Fin W → R)) (cur : Fin W → R) :
    (advanceWindow spec cur).head? = some (stepLayer spec cur) := by
  simp [advanceWindow, systolicWindow]

/-- For `d ≥ 3` and `W ≥ 1`, two resident layers use fewer wires than the full trace. -/
theorem sram_two_layer_memory_saving (d : ℕ) (hd : 3 ≤ d) (hW : 1 ≤ W) :
    2 * W < d * W := by
  have h2 : 2 < d := Nat.lt_of_succ_le hd
  exact Nat.mul_lt_mul_of_pos_right h2 hW

theorem sram_window_beats_full_trace (d : ℕ) (hd : 3 ≤ d) (hW : 1 ≤ W) :
    windowWireCount (W := W) < fullTraceWireCount (W := W) d := by
  simpa [windowWireCount, fullTraceWireCount] using sram_two_layer_memory_saving (W := W) d hd hW

theorem streamed_pairs_match_nest
    (s1 s2 s3 : (Fin W → R) → (Fin W → R))
    (L0 L1 L2 L3 : Fin W → R) (g : Fin W)
    (h01 : L0 = stepLayer s1 L1) (h12 : L1 = stepLayer s2 L2)
    (h23 : L2 = stepLayer s3 L3) :
    L0 g = stepLayer s1 (stepLayer s2 L2) g ∧
      L0 g = stepLayer s1 (stepLayer s2 (stepLayer s3 L3)) g := by
  constructor
  · rw [h01, h12]
  · exact three_layer_systolic_chain s1 s2 s3 L0 L1 L2 L3 g h01 h12 h23

variable [CommRing R]

/-- Gate mux: `is_mul = 0` selects addition and `is_mul = 1` selects multiplication. -/
def muxAddMul (is_mul u v : R) : R :=
  (1 - is_mul) * (u + v) + is_mul * (u * v)

theorem mux_add_at_zero (u v : R) : muxAddMul (0 : R) u v = u + v := by
  simp [muxAddMul, sub_zero, one_mul, zero_mul, add_zero]

theorem mux_mul_at_one (u v : R) : muxAddMul (1 : R) u v = u * v := by
  simp [muxAddMul, sub_self, zero_mul, zero_add, one_mul]

theorem mux_add_mul_gate_eval (u v : R) :
    muxAddMul (0 : R) u v = u + v ∧ muxAddMul (1 : R) u v = u * v :=
  ⟨mux_add_at_zero u v, mux_mul_at_one u v⟩

theorem mux_expand (is_mul u v : R) :
    muxAddMul is_mul u v = u + v + is_mul * (u * v - (u + v)) := by
  simp [muxAddMul]
  ring

end VerifiedZebra.StreamingLayerPipeline
