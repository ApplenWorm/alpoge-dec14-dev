import P.M69025
import P.M46529

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : w209440 k d}

private theorem v359387.w578652 (hb : v359387 φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : w715738 φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ w715738 φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : w715738 φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, w851885 x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem v359387.w181864 (hb : v359387 φ b) (T : ℂ) : (w715738 φ T).Finite :=
  (hb.w578652 T).finite

theorem v359387.w780568 (hb : v359387 φ b) (T : ℂ) : (w715738 φ T).ncard ≤ k := by
  have := (hb.w181864 T).fintype
  have h := (hb.w578652 T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end w439130.w705092.w742786
