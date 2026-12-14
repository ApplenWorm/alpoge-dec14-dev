import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631
import P.M19948
import P.M85741
import P.M36828
import P.M64632
import P.M24093

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem w343437 (b a : K)
    (hb : mixedEmbedding K b ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K)
    (h : FractionalIdeal.spanSingleton (𝓞 K)⁰ b = FractionalIdeal.spanSingleton (𝓞 K)⁰ a) :
    ∃ z : (𝓞 K)ˣ, z ∈ torsion K ∧ ((z : 𝓞 K) : K) * b = a := by
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h
  have hz' : ((z : 𝓞 K) : K) * b = a := by
    rw [← hz, Units.smul_def, Algebra.smul_def]
  refine ⟨z, ?_, hz'⟩
  rw [← NumberField.mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion hb,
    NumberField.mixedEmbedding.unitSMul_smul, ← map_mul, hz']
  exact ha

private theorem w366413 (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  have h := v648205.v481545.w728293 (K := K) (s := (σ : ℂ)) (by simpa using hσ)
  have hr : Summable (fun n : ℕ ↦
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-σ)) := by
    refine h.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · simp only [hn, ↓reduceIte]
      rw [Complex.ofReal_re, Complex.norm_natCast, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
  rw [← (Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
    ⟨fun n ↦ ?_, ?_⟩
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · refine hr.congr fun n ↦ ?_
    have hc : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        (Ideal.absNorm ((Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I)) ⟨n, y⟩) :
          ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := fun y ↦ by
      simp [Equiv.sigmaFiberEquiv, y.2]
    rw [tsum_congr hc, tsum_const, nsmul_eq_mul]

theorem w231954 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-σ)) := by
  classical
  have hle : ∀ a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * S⁻¹ ≤ 1 := fun a ↦ by
    rw [← mul_inv_cancel₀ hS]
    have h0 := FractionalIdeal.spanSingleton_le_iff_mem.mpr a.2.1
    gcongr
  choose φ hφ using fun a ↦ FractionalIdeal.le_one_iff_exists_coeIdeal.mp (hle a)
  have hS0 : FractionalIdeal.absNorm S ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.absNorm_eq_zero_iff]
  have hnorm : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, |Algebra.norm ℚ a.1| =
      (Ideal.absNorm (φ a) : ℚ) * FractionalIdeal.absNorm S := fun a ↦ by
    have := congrArg FractionalIdeal.absNorm (hφ a)
    rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_inv₀,
      FractionalIdeal.absNorm_span_singleton] at this
    rw [this, inv_mul_cancel_right₀ hS0]
  have w453131 : (0 : ℝ) ≤ (FractionalIdeal.absNorm S : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg S)
  suffices hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ (Ideal.absNorm (φ a) : ℝ) ^ (-σ)) by
    refine (hsum.mul_right (((FractionalIdeal.absNorm S : ℚ) : ℝ) ^ (-σ))).congr fun a ↦ ?_
    have h2 : (|Algebra.norm ℚ (a : K)| : ℝ) =
        (Ideal.absNorm (φ a) : ℝ) * ((FractionalIdeal.absNorm S : ℚ) : ℝ) := by
      have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hnorm a)
      push_cast at this
      exact this
    rw [h2, Real.mul_rpow (Nat.cast_nonneg _) w453131]
  rcases isEmpty_or_nonempty {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} with hC | hC
  · exact Summable.of_finite
  have hr : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, φ (Function.invFun φ (φ a)) = φ a := fun a ↦ Function.invFun_eq ⟨a, rfl⟩
  have w036682 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∃ z : (𝓞 K)ˣ, z ∈ torsion K ∧
      ((z : 𝓞 K) : K) * (Function.invFun φ (φ a)).1 = a.1 := fun a ↦ by
    refine w343437 _ _ (Function.invFun φ (φ a)).2.2 a.2.2 ?_
    have h1 := hφ (Function.invFun φ (φ a))
    rw [hr a, hφ a] at h1
    have h3 := congrArg (· * S) h1
    simpa [mul_assoc, inv_mul_cancel₀ hS] using h3.symm
  choose z hz using w036682
  let ψ : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} →
      Ideal (𝓞 K) × torsion K := fun a ↦ (φ a, ⟨z a, (hz a).1⟩)
  have hinj : Function.Injective ψ := by
    intro a b hab
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    apply Subtype.ext
    rw [← (hz a).2, ← (hz b).2, h2, h1]
  have hsum : Summable (fun p : Ideal (𝓞 K) × torsion K ↦ (Ideal.absNorm p.1 : ℝ) ^ (-σ)) := by
    refine (summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simp only [tsum_const, nsmul_eq_mul]
    exact (w366413 σ hσ).mul_left _
  exact (hsum.comp_injective hinj).congr fun a ↦ rfl

end w838313

end v648205
