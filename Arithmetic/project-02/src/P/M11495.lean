import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w128203

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem v964026 (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem w053654 (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    w430315 b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [v964026, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem v237384 (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
    Submodule.span Ω (Set.range fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : Pi.single j (z j) =
      (z j * (d j)⁻¹) • (d (σ (σ.symm j)) • Pi.single (σ (σ.symm j)) (1 : Ω)) := by
    rw [Equiv.apply_symm_apply, smul_smul, inv_mul_cancel_right₀ (hd j)]
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.symm j, rfl⟩)

theorem w005946 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x = w553964 y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [w553964] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem w415629 (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → w267866 L t → Prop) (h : ∀ j ∈ s, w181039 (p j)) :
    w181039 fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ j hj => by simp at hj⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, hb⟩ := hA _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a, ha, fun b hb' i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hb b hb').1
    · exact (hb b hb').2 i hi

end w128203

theorem w128203 : w821903 := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have w308160 : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose w441143 w347197 using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (w441143 j).1 := fun j => (w441143 j).2
  let N : v752461 L t := ⟨⨆ j, (w441143 j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have w729679 : ∀ j, (w441143 j).1 ≤ N.1 := fun j => le_iSup (fun j => (w441143 j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have w669670 : Submodule.span Ω (Set.range e₀) = ⊤ :=
    w128203.v237384 σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have w435530 : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := w128203.v964026 σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have w789555 : ∀ j (b b' : w267866 L t), w267866.w694117 N b b' → l j b = l j b' := fun j b b' h =>
    w128203.w005946 (w308160 j b) (w308160 j b') (w347197 j b b' fun a ha => h a (w729679 j ha))
  have w057948 : w092911 (v930599 l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, w128203.v237384 σ (fun j => c j b) fun j => hc0 j b,
      w128203.w053654 σ b.1 (fun j => l j b) (fun j => c j b) (fun j => w308160 j b) fun j => hcb j b⟩,
      N, _, e₀, w669670, ?_, ?_⟩
    · intro γ b b' w495259 a
      have hs : w267866.w694117 N b b' := fun x hx => by
        rw [w495259 x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (w789555 j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have w525732 : ∀ x, b'.1 x = b.1 (γ x) := w495259
      simp only [w435530, w525732, hl']
    · obtain ⟨a, ha, hab⟩ := w128203.w415629 hM.both Finset.univ (fun j b => w553964 (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        w128203.w005946 (w308160 j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans w094607.symm)
      exact w128203.w053654 σ b.1 (fun j => l j b) (fun _ => 1) (fun j => w308160 j b) fun j => by simp [h1]
  refine ⟨w057948, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, w795580, -⟩ := hD.basis (v930599 l) _ e₀ (by rw [w669670]; exact w057948) hli
  rw [w669670] at w795580
  have hvol : ∀ b : w267866 L t, w553964 (w907786 Ω (v930599 l b) e₀) = -∑ j, w553964 (l j b) := by
    intro b
    have w041700 := w128203.w053654 σ b.1 (fun j => l j b) (fun j => c j b) (fun j => w308160 j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).w267048 _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) w041700
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : w907786 Ω (v930599 l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, w158415 _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (w308160 _ b)]
    simp only [map_inv₀, hcb, w012748, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => w553964 (l j b))]
  have w990265 : (fun b => w553964 (w907786 Ω (v930599 l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => w553964 (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.w327158.v078602 hM.both Finset.univ (fun j b => w553964 (l j b)) fun j _ => (hl j).2
  rw [w795580, w990265, hM.w327158.smul _ _ hs, hsum]
  ring

end w439130.w893729.w657597
