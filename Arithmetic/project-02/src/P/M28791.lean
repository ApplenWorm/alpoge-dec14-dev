import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w104447

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w616277 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (w855606 : ∀ c, w (algebraMap Ω F c) = b c)
    (w119982 : v885827 b w (Submodule.span Ω ({1, x} : Set F))) :
    ∃ a a' : Ω, a ≠ a' ∧ w549286 b w (w739387 x a a') := by
  obtain ⟨r, e, w477261, hon⟩ := w119982
  have h1 : (1 : F) ∈ Submodule.span Ω (Set.range e) := w477261 ▸ Submodule.subset_span (by simp)
  have hx' : x ∈ Submodule.span Ω (Set.range e) := w477261 ▸ Submodule.subset_span (by simp)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h1
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx'
  have hsup : Finset.univ.sup (fun i => b (α i)) = 1 := by
    rw [← hon α, hα, map_one]
  have w713276 : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty] at hsup
      exact absurd hsup (by simp)
    · exact h
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup _ w713276 fun i => b (α i)
  have hα0 : b (α i0) = 1 := w802658 ▸ hsup
  have w996709 : α i0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hα0
    exact zero_ne_one hα0
  set a := γ i0 / α i0 with ha
  have hsub : ∀ e' : Ω, x - algebraMap Ω F e' = ∑ i, (γ i - e' * α i) • e i := by
    intro e'
    have : ∑ i, (γ i - e' * α i) • e i = ∑ i, γ i • e i - e' • ∑ i, α i • e i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
    rw [this, hα, hγ, Algebra.smul_def, mul_one]
  have w800715 : ∀ e' : Ω, b (a - e') ≤ w (x - algebraMap Ω F e') := by
    intro e'
    rw [hsub, hon]
    have : γ i0 - e' * α i0 = α i0 * (a - e') := by
      rw [ha]
      field_simp
    calc b (a - e') = b (γ i0 - e' * α i0) := by rw [this, map_mul, hα0, one_mul]
      _ ≤ _ := Finset.le_sup (f := fun i => b (γ i - e' * α i)) (Finset.mem_univ i0)
  have hmax : ∀ e' : Ω,
      w (x - algebraMap Ω F e') = max (b (a - e')) (w (x - algebraMap Ω F a)) := by
    intro e'
    apply le_antisymm
    · have : x - algebraMap Ω F e' = (x - algebraMap Ω F a) + algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_add w _ _).trans ?_
      rw [w855606, max_comm]
    · refine max_le (w800715 e') ?_
      have : x - algebraMap Ω F a = (x - algebraMap Ω F e') - algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_sub w _ _).trans (max_le le_rfl ?_)
      rw [w855606]
      exact w800715 e'
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ w713276 fun i => b (γ i - a * α i)
  set d := γ j - a * α j with w223204
  have hd : w (x - algebraMap Ω F a) = b d := by
    rw [hsub, hon, hj]
  have w579870 : d ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff, sub_eq_zero] at hd
    exact hx a hd
  have w700477 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 w579870
  refine ⟨a, a + d, ?_, fun c => ⟨w855606 c, ?_⟩⟩
  · intro h
    apply w579870
    linear_combination -h
  · have hF : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 w579870
    have : w739387 x a (a + d) - algebraMap Ω F c =
        (x - algebraMap Ω F (a + d * c)) / algebraMap Ω F d := by
      simp only [w739387, add_sub_cancel_left, map_add, map_mul]
      field_simp
      ring
    rw [this, map_div₀, hmax, hd, w855606]
    rw [show a - (a + d * c) = -(d * c) by ring, Valuation.map_neg, map_mul]
    rw [show max (b d * b c) (b d) = b d * max (b c) 1 by
      rw [mul_max_of_nonneg _ _ zero_le, mul_one]]
    rw [mul_div_cancel_left₀ _ w700477, max_comm]

variable {b : Valuation Ω ℝ≥0}

theorem w479203 (k : w032377) [w030724 Ω F] (w573381 : w338792 L b) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (u : F) :
    ∃ B : Finset Ω, ∀ w, w549286 b w u → ∃ π ∈ B.offDiag, w549286 b w (w739387 x π.1 π.2) := by
  by_cases hu : ∀ c : Ω, u ≠ algebraMap Ω F c
  · have hT := w984841.w904007 hu
    have hfd := (k.w482450.w438562 Ω F u hu).1
    obtain ⟨n, v, -, hl⟩ := k.w117481 L Ω F b w573381 u hT hfd
    have hdisc : ∀ i, ∃ a a' : Ω, a ≠ a' ∧ w549286 b (v i) (w739387 x a a') := fun i => by
      have hg : w549286 b (v i) u := (hl (v i)).2 ⟨i, rfl⟩
      exact w616277 b (v i) x hx (fun c => (hg c).1)
        (k.w052758 L Ω F b w573381 (v i) u hg _ (Module.Finite.span_of_finite Ω (Set.toFinite _)))
    choose a a' w824370 hg using hdisc
    refine ⟨Finset.univ.biUnion fun i => {a i, a' i}, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := (hl w).1 hw
    exact ⟨(a i, a' i), Finset.mem_offDiag.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩, w824370 i⟩, hg i⟩
  · push Not at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨∅, fun w hw => (((k.w349476 L Ω F b w573381 w _).2 hw).2.2.1 c rfl).elim⟩

end w104447

theorem w104447 : w166987 := by
  intro k w604799 L Ω F _ _ _ _ _ _ t ht X b Φ
  have w573381 : w338792 L b.1 := k.v830802 ht b
  have hx : ∀ c : Ω, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  choose w439279 hBf using fun u => w104447.w479203 k w573381 X.x hx u
  set B : Finset Ω := Φ.biUnion w439279 ∪ X.K.support.image (fun y => y.val X.x) ∪ {0, 1} with w332491
  have hB : B.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.2 ⟨by simp [B], by simp [B], zero_ne_one⟩⟩
  have w751357 : ∀ y : w877358 Ω F, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 hy, rfl⟩))
  obtain ⟨S, M, hM, w291484, -⟩ := k.tree L Ω F b.1 w573381 X B hB w751357
  have hg : ∀ u ∈ Φ, ∀ w, w549286 b.1 w u → ∃ i, M.v i = w := fun u hu w hw => by
    obtain ⟨π, hπ, w506377⟩ := hBf u w hw
    refine (w291484 w).2 ⟨π, ?_, w506377⟩
    have hsub : w439279 u ⊆ B := fun a ha => by
      simp only [B, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨u, hu, ha⟩))
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
    exact Finset.mem_offDiag.2 ⟨hsub h1, hsub h2, h3⟩
  exact ⟨S, M, hM, fun u hu β => w604799 L Ω F t ht X b S M hM.pre u (hg u hu) β, hg⟩

end w439130.w893729.v084879
