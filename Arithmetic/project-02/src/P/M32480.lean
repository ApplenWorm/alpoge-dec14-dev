import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w902839 : w661221 := by
  intro k V V' _ _ _ _ _ U U' s hs
  have ex : ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), (∀ l, u l ∈ U) ∧ (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l := by
    refine w866021 (p := fun s => ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), (∀ l, u l ∈ U) ∧
      (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l) (fun u hu q hq => ⟨1, fun _ => u, fun _ => q, fun _ => hu, fun _ => hq,
        by simp⟩) ?_ hs
    rintro _ _ ⟨r, u, q, hu, hq, rfl⟩ ⟨r', u', q', hu', hq', rfl⟩
    exact ⟨r + r', Fin.append u u', Fin.append q q', fun l => Fin.addCases (by simpa using hu) (by simpa using hu') l,
      fun l => Fin.addCases (by simpa using hq) (by simpa using hq') l, by simp [Fin.sum_univ_add]⟩
  obtain ⟨r, u, q, hu, hq, rfl⟩ := ex
  clear hs
  induction r with
  | zero => exact ⟨0, u, q, linearIndependent_empty_type, linearIndependent_empty_type, hu, hq, rfl⟩
  | succ r ih =>
    have dep : ∀ (W : Type) [AddCommGroup W] [Module k W] (w : Fin (r + 1) → W), ¬LinearIndependent k w →
        ∃ (j : Fin (r + 1)) (g : Fin r → k), w j = ∑ l, g l • w (j.succAbove l) := fun W _ _ w h => by
      obtain ⟨g, h1, j, h2⟩ := Fintype.not_linearIndependent_iff.1 h
      refine ⟨j, fun l => (g j)⁻¹ * -g (j.succAbove l), ?_⟩
      rw [Fin.sum_univ_succAbove _ j] at h1
      simp only [mul_smul, neg_smul, ← Finset.smul_sum, Finset.sum_neg_distrib]
      rw [eq_inv_smul_iff₀ h2, eq_neg_iff_add_eq_zero, h1]
    by_cases h1 : LinearIndependent k u
    · by_cases h2 : LinearIndependent k q
      · exact ⟨_, u, q, h1, h2, hu, hq, rfl⟩
      · obtain ⟨j, g, h⟩ := dep V' q h2
        rw [Fin.sum_univ_succAbove _ j, h]
        simpa only [tmul_sum, add_tmul, Finset.sum_add_distrib, smul_tmul] using ih (fun l => g l • u j +
          u (j.succAbove l)) _ (fun l => add_mem (U.smul_mem _ (hu j)) (hu _)) fun l => hq (j.succAbove l)
    · obtain ⟨j, g, h⟩ := dep V u h1
      rw [Fin.sum_univ_succAbove _ j, h]
      simpa only [sum_tmul, tmul_add, Finset.sum_add_distrib, smul_tmul] using ih _ (fun l => g l • q j +
        q (j.succAbove l)) (fun l => hu (j.succAbove l)) fun l => add_mem (U'.smul_mem _ (hq j)) (hq _)

theorem w969705 {k V : Type} [Field k] [AddCommGroup V] [Module k V] {r : ℕ} {e : Fin r → V}
    (h : LinearIndependent k e) : ∃ g : Fin r → V →ₗ[k] k, (∀ (a : Fin r → k) i, g i (∑ l, a l • e l) = a i) ∧
      ∀ i l, g i (e l) = if i = l then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  have h1 : ∀ a : Fin r → k, g (∑ l, a l • e l) = a := fun a => LinearMap.congr_fun hg a
  refine ⟨fun i => LinearMap.proj i ∘ₗ g, fun a i => congrFun (h1 a) i, fun i l => ?_⟩
  simpa [Pi.single_apply] using congrFun (h1 (Pi.single l 1)) i

end w439130.w902588.v878938
