import P.M90662

noncomputable section

namespace w439130.w705092.w897473

open NumberField Height Module Polynomial
open v746865
open w439130.w705092.v746865

namespace w108842

open IsDedekindDomain

theorem w869381 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
    (h : 1 < w x) : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  have hk := Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero _)
    (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm _).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using hk

theorem w849298 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def w677182 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem w605476 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ v834982 E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [v834982]

open Classical in
theorem w372042 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (w846707 : t ≠ 0) (w895881 : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ v834982 E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ v834982 E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have w445726 : 0 < L := Real.log_pos hN1
  have w169137 : 0 < w t := FinitePlace.pos_iff.mpr w846707
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    w869381 w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ w169137 |>.mpr w895881)
  have w270896 : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ v834982 E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v w573381
    refine le_trans ?_ (hu v w573381)
    rw [w849298 w v ((w605476 w v).mp w573381) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ v834982 E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v w573381
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((w605476 w v).mp w573381).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have w920028 : ∀ v ∈ v834982 E {w}, v ∈ T := fun v w573381 ↦ hT v (by
    have h1 := hbound v w573381
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v w573381
    have := mul_pos h2 w445726
    linarith)
  have w062960 : ∀ q : p.primesOver (𝓞 E), (w677182 w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [w677182, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ v834982 E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ w677182 w q) ?_ ?_ ?_ ?_
        · intro q _
          have w573381 : w677182 w q ∈ v834982 E {w} := by
            rw [w605476, w062960]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨w920028 _ w573381, w573381⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← w062960 q₁, ← w062960 q₂, h]
        · intro v w573381
          have hv' := (w605476 w v).mp (Finset.mem_filter.mp w573381).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [w677182]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [w062960]
    _ ≤ ∑ v ∈ T.filter (· ∈ v834982 E {w}), u v :=
        Finset.sum_le_sum fun v w573381 ↦ hbound v (Finset.mem_filter.mp w573381).2

end w108842

theorem w108842 : w711672 := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with w954161
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [w954161])
  rw [hfin, w563039, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ v834982 E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, w846707, w895881, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact w108842.w372042 w t w846707 w895881 u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ v834982 E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ w713276
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply w713276
        rw [w108842.w605476] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v w573381
        obtain ⟨w, -, w573381⟩ := Finset.mem_biUnion.mp w573381
        exact (Finset.mem_filter.mp w573381).1

end w439130.w705092.w897473
