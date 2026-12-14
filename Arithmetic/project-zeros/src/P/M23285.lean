import Mathlib
import P.M33870
import P.M24093

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

private lemma w382836 (K : Type*) [Field K] [NumberField K] {s : ℝ}
    (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  have hs0 : (-s) ≠ 0 := by linarith
  have hL := v648205.v481545.w728293 (K := K) (s := (s : ℂ)) (by simpa using hs)
  have hn : Summable fun n : ℕ =>
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) * (n : ℝ) ^ (-s) := by
    refine hL.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hs0]
    · simp only [hn.ne', ↓reduceIte]
      rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
        div_eq_mul_inv]
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨fun n => ?_, hn.congr fun n => ?_⟩
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    exact Summable.of_finite
  · have e : ∀ c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        (Ideal.absNorm ((Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I) ⟨n, c⟩) :
          ℝ) ^ (-s) = (n : ℝ) ^ (-s) := fun c => by
      simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, c.2]
    rw [tsum_congr e, tsum_const, nsmul_eq_mul]

theorem w366413 (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) :=
  (w382836 K hs).comp_injective
    (fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h)

theorem w791304 {K : Type*} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => ({v ∈ S | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) * (n : ℝ) ^ (-s))
      (S.primeIdealZetaSum s) := by
  have h1 : HasSum (fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s))
      (S.primeIdealZetaSum s) := ((w366413 K hs).subtype S).hasSum
  rw [← (Equiv.sigmaFiberEquiv fun v : S => Ideal.absNorm v.1.asIdeal).hasSum_iff] at h1
  refine h1.sigma fun n => ?_
  have : Finite {v : S // Ideal.absNorm v.1.asIdeal = n} := by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
    refine Finite.of_injective
      (fun c : {v : S // Ideal.absNorm v.1.asIdeal = n} =>
        (⟨c.1.1.asIdeal, c.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n})) ?_
    intro a b h
    exact Subtype.ext (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext
      (congrArg Subtype.val h)))
  have hf : Summable fun c : {v : S // Ideal.absNorm v.1.asIdeal = n} =>
      ((fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ∘
        (Equiv.sigmaFiberEquiv fun v : S => Ideal.absNorm v.1.asIdeal)) ⟨n, c⟩ :=
    Summable.of_finite
  convert hf.hasSum using 1
  have e : ∀ c : {v : S // Ideal.absNorm v.1.asIdeal = n},
      ((fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-s)) ∘
        (Equiv.sigmaFiberEquiv fun v : S => Ideal.absNorm v.1.asIdeal)) ⟨n, c⟩ =
        (n : ℝ) ^ (-s) := fun c => by
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, c.2]
  rw [tsum_congr e, tsum_const, nsmul_eq_mul]
  congr 2
  exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S)
    (fun v => Ideal.absNorm v.asIdeal = n))).symm

end v043024

end w507089

end v648205
