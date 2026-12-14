import Mathlib
import P.M33870
import P.M20871
import P.M58045

namespace v648205

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace w043154

variable {K : Type*} [Field K] [NumberField K]

private lemma v919024 (c : w043154 K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold w043154.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma v547014 (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem w307085 (n : ℕ) :
    (v122109 K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [v919024, v547014]
  simp [w043154.v122109]

theorem w618041 (s : ℂ) : (v122109 K).w040367 s = dedekindZeta K s := by
  simp only [w043154.w040367, dedekindZeta]
  congr 1
  funext n
  exact w307085 n

theorem w230767 (s : ℂ) :
    (v122109 K).v368909 s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [w043154.v368909, w043154.v122109]

theorem w741520 : (v122109 K).v137734 := fun _ _ _ => rfl

theorem w016108 (c : w043154 K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [v919024, v547014]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem v672740 (c : w043154 K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end w043154

end v648205
