module
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

noncomputable section
namespace w387988.w430892.w793169
open NumberField Module

private theorem w038942 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

private theorem w914577 {k : Type} [Field k] [NumberField k] (c : k) :
    ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ ((y : k) * c) := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  exact ⟨y, hy, by simpa [zsmul_eq_mul] using hint⟩

theorem w803792 {k : Type} [Field k] [NumberField k] (s : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (τ : k →+* F), ∀ c ∈ s,
      (∀ w : FinitePlace F, w ((R : F) * τ c) ≤ 1) ∧ ∀ v : InfinitePlace F, v (τ c) ≤ R := by
  choose y hy hint using fun c : k => w914577 c
  set D : ℕ := (∏ c ∈ s, y c).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => hy c)
  have w906694 : ∀ c ∈ s, IsIntegral ℤ ((D : k) * c) := by
    intro c hc
    obtain ⟨m, hm⟩ : y c ∣ (D : ℤ) := Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem y hc)
    have : (D : k) * c = (m : k) * ((y c : k) * c) := by
      have h := congrArg (fun n : ℤ => (n : k)) hm
      simp only [Int.cast_natCast, Int.cast_mul] at h
      rw [h]; ring
    rw [this]
    simpa using (isIntegral_algebraMap (R := ℤ) (A := k) (x := m)).mul (hint c)
  set B : ℝ := ∑ σ : k →+* ℂ, ∑ c ∈ s, ‖σ c‖
  set N : ℕ := ⌈B⌉₊ + 1
  refine ⟨D * N, Nat.mul_pos hD (Nat.succ_pos _), fun F _ _ τ c hc => ⟨fun w => ?_, fun v => ?_⟩⟩
  · have w428092 : IsIntegral ℤ ((D : F) * τ c) := by
      simpa using (w906694 c hc).map τ.toIntAlgHom
    have hN : w (N : F) ≤ 1 := by simpa using w038942 w (N : 𝓞 F)
    have w058356 : w ((D : F) * τ c) ≤ 1 := w038942 w ⟨_, w428092⟩
    have : ((D * N : ℕ) : F) * τ c = (N : F) * ((D : F) * τ c) := by push_cast; ring
    rw [this, map_mul]
    exact mul_le_one₀ hN (apply_nonneg w _) w058356
  · have h1 : v (τ c) = ‖(v.embedding.comp τ) c‖ := (InfinitePlace.norm_embedding_eq v (τ c)).symm
    have h2 : ‖(v.embedding.comp τ) c‖ ≤ ∑ c ∈ s, ‖(v.embedding.comp τ) c‖ :=
      Finset.single_le_sum (f := fun c => ‖(v.embedding.comp τ) c‖) (fun _ _ => norm_nonneg _) hc
    have h3 : ∑ c ∈ s, ‖(v.embedding.comp τ) c‖ ≤ B :=
      Finset.single_le_sum (f := fun σ : k →+* ℂ => ∑ c ∈ s, ‖σ c‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have h4 : B ≤ (N : ℝ) := by
      have := Nat.le_ceil B
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    have h5 : (N : ℝ) ≤ ((D * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left N hD
    linarith

theorem w600397 {F : Type} [Field F] [NumberField F] {R : ℕ} (hR : 0 < R) :
    ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ = finrank ℚ F * Real.log R := by
  have hx : ((R : F))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hR.ne')
  have h1 : ∀ w : FinitePlace F, (w (R : F))⁻¹ = w ((R : F)⁻¹) := fun w => (map_inv₀ w _).symm
  simp_rw [h1]
  rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx), FinitePlace.prod_eq_inv_abs_norm hx]
  have : ((R : F))⁻¹ = algebraMap ℚ F ((R : ℚ)⁻¹) := by simp
  rw [this, Algebra.norm_algebraMap]
  simp [Real.log_inv, Real.log_pow]

theorem w658724 {F : Type} [Field F] [NumberField F] (t : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * t = finrank ℚ F * t := by
  rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq (K := F), Nat.cast_sum]

theorem w466381 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero (K := F))
    exact_mod_cast this
  have := Real.log_nonneg h
  linarith

end w387988.w430892.w793169
