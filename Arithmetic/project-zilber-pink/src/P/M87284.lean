import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631
import P.M21366
import P.M64632
import P.M47694
import P.M67164

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w335454 (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (w984611 y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * w894021 y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * w894021 y v.1)⁻¹) =
      t ^ w605814 K A * ∏ v ∈ A, Real.exp (w984611 (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * w894021 y v = Real.exp (w984611 y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, w894021]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, w207165, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (w984611 y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (w984611 y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * w984611 y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * w984611 y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [w922661, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(w984611 y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, w984611 y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -w984611 y v.1 / 2 = -(∑ v ∈ A, w984611 y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, w605814]
  ring

private lemma w130776 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (w155203 : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    w252402 A y * v384309 (Λ : Set K) w A (fun v ↦ 1 / t * w894021 y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ w605814 K A : ℝ) : ℂ)) *
        (w252402 A (-y) * v384309 (v394382 (M : Set K))
          (w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * w894021 (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * w894021 y v := fun v ↦ by unfold w894021; positivity
  have hinv : (fun v ↦ (1 / t * w894021 y v)⁻¹) = fun v ↦ t * w894021 (-y) v := by
    funext v
    simp only [w894021, w207165, Real.exp_neg]
    field_simp
  rw [w817664 Λ M hΛ hM w155203 A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (w335454 A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold w252402
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * v384309 (v394382 (M : Set K))
          (w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * w894021 (-y) v)) * hs

theorem w913571 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (w155203 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * w194233 A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    w376062 (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ w605814 K A : ℝ) : ℂ)) *
        w376062 (v394382 (M : Set K)) (w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, w453078⟩ := w862166 M hM
  set ŵ := w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with w490290
  have w454381 : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * w194233 A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ w808756 Λ M hM w155203 A w hper hunit ε a (by rw [← w453078]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    w252402 A y * v384309 (v394382 (M : Set K)) ŵ A (fun v ↦ t * w894021 y v) with hh
  have w229796 : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← w453078]
    exact w370516 M' ŵ A w454381 t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (w068149 K)
      (volume : Measure (logSpace K)) := by
    unfold w068149
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' w068149 K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : w376062 (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ w605814 K A : ℝ) : ℂ)) *
        ∫ y in w068149 K, h (-y) := by
    unfold w376062
    rw [← integral_const_mul]
    congr 1
    funext y
    exact w130776 Λ M hΛ hM w155203 A w B hper hw t ht y
  have hneg : ∫ y in w068149 K, h (-y) = ∫ y in Neg.neg ⁻¹' w068149 K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (w068149 K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' w068149 K, h y = ∫ y in w068149 K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact w229796 x ε
  rw [key, hneg, hfd]
  rfl

end w838313

end v648205
