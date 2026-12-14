import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w169017 (hC : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.v010477 z i (∑ j, c j • r j) = ∑ j, c j * P.v010477 z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.w695463 k F P z hz
  have key : ∀ f, P.v010477 z i f = (φ f).coeff i := by
    intro f
    have w628890 : (Function.support fun i => P.v010477 z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.v121985 f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [w877358.v010477, not_le.mp h])
    simp only [hφ f, w877358.v891008, w628890, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem w908755 : w335094 := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (w877358 k F), ∀ x, x ∈ T ↔ C x ∧ x.v121985 u ≠ 0 :=
    ⟨_, fun x => (w569164 hC C hu).mem_toFinset⟩
  have w472461 : ∀ x, C x → 0 ≤ x.v121985 u := fun x hx => (x.w428718 hu).1 (hint x hx).1
  have w725415 : ∑ x ∈ T, (x.v121985 u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.v121985 u = n :=
      (w171112 C (fun x => x.v121985 u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.v121985 u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (w472461 x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.v121985 u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.v010477 p.1.1.v901826 (p.1.2 : ℤ) (r j)
      map_add' := by
        intro c c'
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext p
        simp [Finset.mul_sum, mul_assoc] }
  have hdim : finrank k (I → k) < finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_sigma, Fintype.card_fin]
    simp only [Finset.card_range]
    omega
  obtain ⟨c, w982931, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.v494659 0 (∑ j, c j • r j) := x.w479887 hC.w252861 _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.w058150 hC.w633397 (x.w133803 hC.w041664 (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases w254762 : x ∈ T
  · have hz := x.w768506 hC.w477299
    have w639332 : ∀ i : ℕ, i < (x.v121985 u).toNat → x.v010477 x.v901826 i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨w254762, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp w982931]
        rfl
      rw [w169017 hC x hz]
      exact h
    have hgn : 0 ≤ x.v121985 (∑ j, c j • r j) := (x.w428718 hg).1 hg0
    have hle : x.v121985 u ≤ x.v121985 (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.w604795 k F x x.v901826 _ hz hg).2
      have h := w639332 (x.v121985 (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.w620740 hC.w633397 hg hu]
    omega
  · have h0 : x.v121985 u = 0 := by
      by_contra h
      exact w254762 ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.w058150 hC.w633397 hg0 (x.w981085 hC hu h0)

end w439130.w902588.w984841
