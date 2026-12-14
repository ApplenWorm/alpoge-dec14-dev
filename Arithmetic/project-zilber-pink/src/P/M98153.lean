module

public import P.M17602

import P.M65838

import P.M05623

@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace w357961.w080701.w839857

open w903466 w560912

variable {L : Type*} [w694147 L] {n n' x y : w560912 L}

theorem w035993 (x y : w560912 L) : (x ⊓ y).v008408 = (w663959 x y).map fun p => min p.1 p.2 := by
  refine w556583 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], w076839]; rfl
theorem v840650 (x y : w560912 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂w663959 x y = y.v463997 - (x.v933416 r ⊓ y).v463997 := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y) :=
    (w039952 x y).integrable one_le_two
  rw [w560912.v463997, w560912.v463997, w035993, w773476, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← w362420 x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((w317781 x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem w338662 (h : w880964 n n') (hx : w746031 n n' x) (hy : w746031 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).v463997 = (x ⊓ y).v463997 + n.v463997 := by
  have e1 := w132437 (le_inf (w570544 inf_le_left le_rfl) (w570544 inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := w132437 (le_inf
    (by simpa [h.w527326 hx] using w570544 (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.w527326 hy] using w570544 (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [w115079] at e1 e2; linarith [h.v463997]
theorem w389155 (hx : w746031 n n' x) (r : ℝ) : w746031 n n' (x.v933416 r) :=
  fun a => hx (a - r)
theorem w557837 (h : w880964 n n') (hx : w746031 n n' x) (hy : w746031 n n' y) :
    ((w663959 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (w663959 x y).map fun q => q.1 - q.2 := by
  rw [w240448 (y ⊞₂ n), w240448 y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : w560912 L) : Integrable id ((w663959 u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((w039952 u v).integrable one_le_two).sub ((w317781 u v).integrable one_le_two))
  refine w496227.w720294 (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    v840650, v840650, ← w861523, w338662 h (w389155 hy r) hx,
    w115079]; ring

end w357961.w080701.w839857
