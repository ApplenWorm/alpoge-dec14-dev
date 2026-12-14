import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M64436
import P.M71685

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w337786 (hr : w590000) (v : HeightOneSpectrum (𝓞 K)) :
    (w043416 (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have w573381 : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, w544475, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold w043416
  rw [h]
  simp

theorem w226271 (hr : w590000) (n : ℕ) :
    (w043416 (K := K) (L := L) hr 1).v471415 n = (v481545.w253713 K n : ℂ) := by
  unfold w043154.v471415 v481545.w253713
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w337786 (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem w237881 (hr : w590000) {s : ℂ} (hs : 1 < s.re) :
    (w043416 (K := K) (L := L) hr 1).w040367 s = dedekindZeta K s := by
  rw [w043154.w619656 _ hs, v481545.w190263 hs]
  congr 2
  funext n
  rw [w226271 (L := L) hr n]

end

end w636409
end v648205
