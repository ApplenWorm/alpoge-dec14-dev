import P.M76929

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w230523 (v407895 w142498 w011396 w704041 Std w707904)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w547785 (m1 : w819929) (T : w300491 (g + r)) : w240665 ⊥ T = w228282.v804134 T := sup_eq_left.2 fun A hA => by
  obtain ⟨_, rfl, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
  have := ((m1 g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simp only [one_smul, add_zero, mul_zero, add_eq_left] at this
  exact this ▸ zero_mem _

theorem w132985 (w066881 : w867821) (v : w228282.w772616 g r ℚ) {s : w599178 r ℚ} (h : s.IsSymm) : v879467 (v453658 1 v s) :=
  (((w066881 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, h, rfl⟩

theorem w875859 (w066881 : w867821) (v : w228282.w772616 g r ℚ) {s : w599178 r ℚ} (h : s.IsSymm) (t : ℚ) {a} (w S) (ha : w238469 a) :
    v453658 1 v s * v602622 t a w S * (v453658 1 v s)⁻¹ = v602622 t a (w - a * v + t • v) (S + w601501 v w - (2 : ℚ)⁻¹ • w601501 v (a * v) + (2 * t) • s) := by
  rw [(((w066881 g r).1 ℚ).2.2 1 (one_mem _) v s).2.2 t a w S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (w132985 w066881 v h).1)]
  simp

theorem w507680 (w894543 : w907858) (w079641 : v972529) {T : w300491 (g + r)} (h : T ∈ w982834 g r) (v : w228282.w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm)
    (hT : w913766 (v453658 1 v s) T ∈ w982834 g r) : v918804 (w913766 (v453658 1 v s) T) = v918804 T ∧ w340883 (w913766 (v453658 1 v s) T) = w340883 T + w343542 v ∧
      w833695 (w913766 (v453658 1 v s) T) = v873229 T v + v708981 (w343542 s) := by
  obtain ⟨a1, a2, -⟩ := (w894543 g r).1 T h
  have e := ((w894543 g r).2.1 (v918804 T) h.2 (w340883 T) _ a2).2.2.2.2 1 (one_mem _) v s hs
  rw [show v749107 _ (w340883 T) (w833695 T) = T from a1, ((w079641 g).2.2.1 _).1, show toR (1 : v460876 g ℚ) = 1 from map_one w230523.w735801,
    Matrix.one_mul, show w833695 T + v708981 _ = v873229 T v + v708981 (w343542 s) by
      rw [v873229, add_assoc, add_comm (w343542 s)]
      exact congrArg _ (Matrix.map_add _ ofReal_add _ _)] at e
  have := (w894543 g r).2.1 (v918804 T) h.2 (w340883 T + w343542 v) (v873229 T v + v708981 (w343542 s)) ((a2.add (IsSymm.map (IsSymm.smul (by
    simp [IsSymm, w601501, Matrix.mul_assoc, sub_eq_neg_add, add_comm]) _) _)).add ((hs.map _).map _))
  rw [e]
  exact ⟨this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem w022702 (x : Ext) : w344814 := by
  obtain ⟨f, -, -, ⟨m1, w066881, w894543, w258653, w743280, w399601, w605206⟩, -⟩ := x
  intro g r T hT v₀ U s₀ L mU w250711
  have w391106 : ∀ T ∈ w982834 g r, ∀ v s, s.IsSymm → w913766 (v453658 1 v s) T ∈ w982834 g r ∧
      w773707 (v453658 1 v s) (w228282.v804134 T) (w228282.v804134 (w913766 (v453658 1 v s) T)) := fun T h v s hs =>
    ⟨((w258653 g r T h).2.2.2 _ (w132985 w066881 v hs)).1, by simpa only [w547785 m1] using (w399601 g r _ (w132985 w066881 v hs)).2.2.1 ⊥ T h⟩
  obtain ⟨h0, c0⟩ := w391106 T hT v₀ s₀ w250711.1
  obtain ⟨e1, e2, w694113⟩ := w507680 w894543 f.hL2 hT v₀ w250711.1 h0
  generalize w913766 (v453658 1 v₀ s₀) T = T₀ at h0 c0 e1 e2 w694113
  have am := ((f.w229907 g).2.2.2.2 (v918804 T) hT.2).1
  have w881442 : w279396 (w810138.v804134 (v918804 T)) U L := ⟨am.2.1, w250711.2.1, mU.1, w250711.2.2.1⟩
  refine le_antisymm (((w743280 g r).2.2 T₀ h0).2.1 _ ((((w605206 g r T₀ h0).2.1 _ _ _ w881442).1.2
    ⟨e1 ▸ am, e2 ▸ mU.2.1, w694113 ▸ w250711.2.2.2.1⟩).2.2)) ?_ ▸ c0
  obtain ⟨v₁, s₁, w419095, hw⟩ := (w605206 g r T₀ h0).1
  obtain ⟨h1, c1⟩ := w391106 T₀ h0 v₁ s₁ w419095
  obtain ⟨d1, d2, d3⟩ := w507680 w894543 f.hL2 h0 v₁ w419095 h1
  generalize w913766 (v453658 1 v₁ s₁) T₀ = T₁ at h1 c1 d1 d2 d3 hw
  have a1 := ((w743280 g r).2.2 T₁ h1).1
  obtain ⟨t1, -, w087246, -⟩ := (w605206 g r T₁ h1).2.2.1 _ a1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace w087246 := w087246 hw
  rw [(w605206 g r T₁ h1).2.2.2 hw, d1, e1] at t1 w087246
  generalize v527400 (w228282.v804134 T₁) = U₁ at t1 w087246
  generalize v638756 (w228282.v804134 T₁) = L₁ at t1 w087246
  rw [w087246] at a1 c1
  obtain ⟨-, w747348, w583709⟩ := ((w605206 g r T₁ h1).2.1 _ _ _ t1).1.1 a1
  rw [d2, e2] at w747348
  have w013148 : U ≤ U₁ := w656596 f (τ := v918804 T) hT.2 mU t1.2.2.1 (v₁ := v₀ + v₁) (by
    rwa [show w343542 (v₀ + v₁) = w343542 v₀ + w343542 v₁ from Matrix.map_add _ Rat.cast_add _ _, ← add_assoc])
  have u0 := Submodule.span_mono (Set.image_mono w013148) mU.2.1
  have u1 : v₁ ∈ U₁ := w549892 (K := ℝ) ((Submodule.add_mem_iff_right _ u0).1 w747348)
  rw [d3, v873229, add_right_comm, Submodule.add_mem_iff_left _ (w568249 (Submodule.smul_mem _ _
    (w206354 (t1.2.2.2 _ u1) (e2 ▸ u0)))), w694113] at w583709
  have lL : L ≤ L₁ := w842620 w250711 t1.2.1 (fun w hw w' hw' => t1.2.2.2 _ (w013148 hw) _ (w013148 hw')) (s₁ := s₀ + s₁) (by
    rwa [show v708981 (w343542 (s₀ + s₁)) = v708981 (w343542 s₀) + v708981 (w343542 s₁) from Matrix.map_add _ (Rat.cast_add (α := ℂ)) _ _, ← add_assoc])
  have w780697 : s₁ ∈ L₁ := w549892 (K := ℂ) ((Submodule.add_mem_iff_right _
    (Submodule.span_mono (Set.image_mono lL) w250711.2.2.2.1)).1 w583709)
  intro A hA
  obtain ⟨c, -, a, ha, w, hw, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ w881442).1 A).1 hA
  rw [c1, w875859 w066881 _ w419095 _ _ _ (w881442.1 a ha)]
  exact (((m1 g r).2.2.2 _ _ _ _ t1).1 _).2 ⟨c, by simp, a, ha, _, add_mem (sub_mem (w013148 hw) (t1.2.2.1 a ha _ u1))
    (U₁.smul_mem _ u1), _, add_mem (sub_mem (add_mem (lL hS) (t1.2.2.2 _ u1 _ (w013148 hw)))
      (L₁.smul_mem _ (t1.2.2.2 _ u1 _ (t1.2.2.1 a ha _ u1)))) (L₁.smul_mem _ w780697), rfl⟩

end w228282.w205746
