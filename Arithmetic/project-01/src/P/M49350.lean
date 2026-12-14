import Mathlib

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w675311.w881619

theorem w552734 {L ι : Type} [Field L] {m : ℕ} (c : ι → Fin m → L)
    (h : ∀ u : Fin m → L, (∀ β, ∑ j, u j * c β j = 0) → u = 0) :
    ∃ α : Fin m → ι, (Matrix.of fun j l => c (α l) j).det ≠ 0 := by
  have htop : Submodule.span L (Set.range c) = ⊤ := by
    by_contra w713276
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w713276)
    apply hφ
    have hu := h (fun j => φ fun k => if j = k then 1 else 0) fun β => by
      have h0 : φ (c β) = 0 := hle (Submodule.subset_span ⟨β, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ φ (c β)] at h0
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h0
      rw [smul_eq_mul, mul_comm]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ φ x, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (φ fun k => if j = k then 1 else 0) = 0 := congrFun hu j
    rw [hj, smul_zero]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq L (Set.range c)
  have hm : Module.finrank L (Submodule.span L (Set.range c)) = m := by
    rw [htop, finrank_top]
    simp
  choose α hα using hf
  refine ⟨fun l => α (Fin.cast hm.symm l), ?_⟩
  have h1 : LinearIndependent L (Matrix.of fun j l => c (α (Fin.cast hm.symm l)) j).col := by
    have h2 := hli.comp (Fin.cast hm.symm) (Fin.cast_injective _)
    have h3 : (Matrix.of fun j l => c (α (Fin.cast hm.symm l)) j).col = f ∘ Fin.cast hm.symm := by
      funext l j
      exact congrFun (hα _) j
    rwa [h3]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h1)).ne_zero

theorem w626045 {L : Type} [Field L] {m : ℕ} (j : Fin m) (u : Fin m → L) :
    (Matrix.updateRow (1 : Matrix (Fin m) (Fin m) L) j u).det = u j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
  rfl

theorem w052614 {L σ : Type} [Field L] (p : MvPolynomial σ L) : (Set.range fun γ => p.coeff γ).Finite := by
  refine ((p.support.finite_toSet.image fun γ => p.coeff γ).insert 0).subset ?_
  rintro _ ⟨γ, rfl⟩
  by_cases h : p.coeff γ = 0
  · exact Or.inl h
  · exact Or.inr ⟨γ, mem_support_iff.2 h, rfl⟩

theorem w730648 {L σ : Type} [Field L] {m : ℕ} (O : ValuationSubring L) (G : Fin m → MvPolynomial σ L)
    (hli : ∀ u : Fin m → L, ∑ j, u j • G j = 0 → u = 0)
    (hfin : (Set.range fun α : Fin m → σ →₀ ℕ => (Matrix.of fun j l => (G j).coeff (α l)).det).Finite) :
    ∃ (α : Fin m → σ →₀ ℕ) (G₀ : Fin m → MvPolynomial σ O),
      (∀ l, map O.subtype (G₀ l) ∈ Submodule.span L (Set.range G)) ∧
      ∀ f ∈ Submodule.span L (Set.range G), f = ∑ l, f.coeff (α l) • map O.subtype (G₀ l) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : (Fin m → σ →₀ ℕ) → L, ∀ α, D α = (Matrix.of fun j l => (G j).coeff (α l)).det :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨α₀, h₀⟩ := w552734 (fun (β : σ →₀ ℕ) j => (G j).coeff β) fun u hu => hli u (by
    ext β
    rw [coeff_sum]
    simpa [coeff_smul] using hu β)
  obtain ⟨_, ⟨α, rfl⟩, hmax⟩ := Set.exists_max_image _ O.valuation hfin ⟨_, α₀, rfl⟩
  have w098429 : ∀ α', O.valuation (D α') ≤ O.valuation (D α) := fun α' => by
    rw [hD, hD]
    exact hmax _ ⟨α', rfl⟩
  have w713276 : D α ≠ 0 := fun h => h₀ (by
    have h1 := w098429 α₀
    rw [h, map_zero, le_zero_iff, hD] at h1
    exact (map_eq_zero _).1 h1)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin m) L, M = Matrix.of fun j l => (G j).coeff (α l) := ⟨_, rfl⟩
  have w682920 : M.det = D α := by rw [hD, hM]
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 (w682920 ▸ w713276)
  have hint : ∀ l β, (∑ i, M⁻¹ l i • G i).coeff β ∈ O := fun l β => by
    have h1 := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer M (fun i => (G i).coeff β) hu) l
    have h2 : M.cramer (fun i => (G i).coeff β) l = D (Function.update α l β) := by
      rw [Matrix.cramer_apply, hD]
      congr 1
      ext i k
      rw [Matrix.updateCol_apply]
      by_cases hk : k = l
      · subst hk
        simp
      · simp [hk, hM]
    have h3 : (∑ i, M⁻¹ l i • G i).coeff β = D (Function.update α l β) / D α := by
      rw [eq_div_iff w713276, ← h2, ← h1, coeff_sum, mul_comm, ← w682920]
      simp [Matrix.mulVec, dotProduct, coeff_smul]
    rw [h3, ← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (w098429 _) zero_le'
  have hlift : ∀ l, ∃ g : MvPolynomial σ O, map O.subtype g = ∑ i, M⁻¹ l i • G i := fun l =>
    mem_range_map_iff_coeffs_subset.2 fun x hx => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hx
      exact ⟨⟨_, hint l β⟩, rfl⟩
  choose G₀ hG₀ using hlift
  refine ⟨α, G₀, fun l => ?_, fun f hf => ?_⟩
  · rw [hG₀]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have h1 : ∀ i, ∑ l, (G j).coeff (α l) * M⁻¹ l i = (1 : Matrix (Fin m) (Fin m) L) j i := fun i => by
        rw [← Matrix.mul_nonsing_inv M hu, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rw [hM]
        rfl
      simp only [hG₀, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    | zero => simp
    | add x y _ _ hx hy =>
      have h1 : ∀ β, (x + y).coeff β = x.coeff β + y.coeff β := fun β => by simp
      simp only [h1, add_smul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
    | smul c x _ hx =>
      simp only [coeff_smul, smul_eq_mul, mul_smul]
      rw [← Finset.smul_sum, ← hx]

end w675311.w881619
