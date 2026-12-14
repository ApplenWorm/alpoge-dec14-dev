module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.LSeries.SumCoeff

@[expose] public section

namespace w883580

open Filter Ideal NumberField Topology Asymptotics

variable (K : Type*) [Field K] [NumberField K]

theorem w231474 :
    ∃ l : ℝ, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / n) atTop
        (𝓝 l) := by
  refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n ↦ ?_⟩
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem w652997 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  obtain ⟨l, hl⟩ := w231474 K
  exact LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hl))
    (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs

theorem w427522 {I : Ideal (𝓞 K)} {n : ℕ} (hI : absNorm I = n) (hn : n ≠ 0) :
    I ≠ ⊥ := by
  rintro rfl
  exact hn (by rw [← hI, absNorm_bot])

instance w343851 (n : ℕ) : Finite {I : Ideal (𝓞 K) // absNorm I = n} :=
  (finite_setOfPred_absNorm_eq n).to_subtype

instance w229797 (n : ℕ) :
    Finite {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} :=
  Finite.of_injective (fun I ↦ (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // absNorm I = n}))
    fun I J h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)

theorem w547561 {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
  Nat.card_congr
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, w427522 K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance w881744 :
    IsEmpty {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = 0} :=
  ⟨fun I ↦ I.1.2 (absNorm_eq_zero_iff.mp I.2)⟩

theorem w657468 (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) : 0 < absNorm I.1 :=
  Nat.pos_of_ne_zero fun h ↦ I.2 (absNorm_eq_zero_iff.mp h)

theorem w366413 {s : ℝ} (hs : 1 < s) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℝ) ^ (-s)) := by
  have hL := (w652997 K (s := s) (by simpa using hs)).norm
  rw [← (Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun n ↦ Summable.of_finite, hL.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      (absNorm ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1)
        ⟨n, y⟩).1 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc]
  rw [tsum_const, w547561 K hn, LSeries.norm_term_eq]
  simp only [hn, ↓reduceIte]
  rw [nsmul_eq_mul, Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

theorem w171681 {w : ℂ} (hw : 1 < w.re) :
    dedekindZeta K w = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  have hsum : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm I.1 : ℂ) ^ (-w)) := by
    refine (w366413 K hw).of_norm_bounded fun I ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (w657468 K I), Complex.neg_re]
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1).hasSum_iff.mpr
    hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, dedekindZeta, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      (absNorm ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ absNorm I.1)
        ⟨n, y⟩).1 : ℂ) ^ (-w) = (n : ℂ) ^ (-w) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_const, w547561 K hn, LSeries.term_def]
  simp only [hn, ↓reduceIte]
  rw [nsmul_eq_mul, Complex.cpow_neg, div_eq_mul_inv]

end w883580
