import Mathlib
import P.M33870
import P.M62015
import P.M71685
import P.M59208
import P.M29738

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem w267509 {K : Type} [Field K] [NumberField K] (c : w043154 K) (s : ℂ) :
    c.v368909 s = Gammaℝ s ^ (nrRealPlaces K - c.w340140.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.w340140.card + nrComplexPlaces K) := by
  unfold w043154.v368909
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w309355 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ w203552 K L, (w043416 hr ψ).v368909 s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [w267509]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (w203552 K L).card = Nat.card Gal(L/K) := w244017 hab
  have hS := w513599 hr hab
  have hle : ∀ ψ ∈ w203552 K L, (w043416 hr ψ).w340140.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (w043416 hr ψ).w340140
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have w795580 : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have w900837 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ w203552 K L, ((w043416 hr ψ).w340140.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have w860464 : ∑ ψ ∈ w203552 K L, ((nrRealPlaces K - (w043416 hr ψ).w340140.card +
      nrComplexPlaces K) + (w043416 hr ψ).w340140.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at w860464
  have h1 : ∑ ψ ∈ w203552 K L, (nrRealPlaces K - (w043416 hr ψ).w340140.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← w900837] at w795580
    rw [← hK, ← hL] at w795580
    generalize ∑ ψ ∈ w203552 K L, (nrRealPlaces K - (w043416 hr ψ).w340140.card +
      nrComplexPlaces K) = X at w860464 ⊢
    generalize ∑ ψ ∈ w203552 K L, (w043416 hr ψ).w340140.card = S at w860464 hS
    generalize Nat.card Gal(L/K) = n at w860464 hS w795580
    generalize nrRealPlaces L = a at w795580 ⊢
    generalize nrComplexPlaces L = b at w795580 hS ⊢
    generalize nrRealPlaces K = c at w795580 w860464
    generalize nrComplexPlaces K = d at w795580 w860464 hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at w795580
    rw [e2] at w860464
    generalize n * c = w597550 at w795580 w860464
    generalize n * d = nd at w795580 w860464 hS
    omega
  rw [h1, h2]

end

end w636409
end v648205
