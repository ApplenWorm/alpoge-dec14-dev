import Mathlib
import P.M33870
import P.M62015
import P.M11268
import P.M90195
import P.M84776

namespace v648205
namespace w636409

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w204453 {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (w871426 σ)))
    (hw : w ∈ w698405 (w080822 σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (w871426 σ))) :
    ∃ Q ∈ w613418 σ (Ideal.absNorm w.asIdeal), w271174 (w871426 σ) Q = w := by
  obtain ⟨Q, w544475, w662433, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have w015511 : Q.ramificationIdx (𝓞 (w871426 σ)) = 1 :=
    (w561362 (K := w871426 σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨w662433.symm⟩
  have w692474 : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, w015511]
  have w715335 : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [w692474] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := w561362.mpr w715335
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← w662433, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (w871426 σ) ⧸ Q.under (𝓞 (w871426 σ))) := by
    rw [w662433, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have w379302 : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (w561063 σ (x : L)).symm
  refine ⟨⟨Q, w544475.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, w379302, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext w662433

end

end w636409
end v648205
