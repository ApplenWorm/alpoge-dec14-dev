import Mathlib
set_option autoImplicit false
noncomputable section
namespace w399838.C.w703395
open Matrix IntermediateField

theorem w769529 {K K' : Type} [Field K] [Field K'] {n : ℕ} (f : K →+* K') (A : Matrix (Fin n) (Fin n) K) :
    (A.map f)⁻¹ = A⁻¹.map f := by
  have a : (A.map f).adjugate = A.adjugate.map f := (f.map_adjugate A).symm
  have d : (A.map f).det = f A.det := (f.map_det A).symm
  ext i j
  simp [inv_def, a, d]
theorem v791119 {A : Type} [CommRing A] {N : ℕ} (d : Derivation ℤ A A) (c : Fin N → Matrix (Fin N) (Fin N) A)
    (Γ : Matrix (Fin N) (Fin N) A) (r : Fin N → A) (j k : Fin N) (h : Γ * c j - c j * Γ = (c j).map d + ∑ p, Γᵀ j p • c p) :
    ((d ∘ r + r ᵥ* Γ) ᵥ* c j) k = d ((r ᵥ* c j) k) + (∑ p, (r ᵥ* c j) p * Γ p k + ∑ p, Γ p j * (r ᵥ* c p) k) := by
  have e : d ((r ᵥ* c j) k) = ((d ∘ r) ᵥ* c j) k + (r ᵥ* (c j).map d) k := by
    simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib, map_apply, Function.comp]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [add_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 h, vecMul_add, vecMul_add, ← vecMul_vecMul, vecMul_sum, e]
  simp only [Pi.add_apply, Finset.sum_apply, vecMul_smul, Pi.smul_apply, smul_eq_mul, transpose_apply]
  rw [show (r ᵥ* c j ᵥ* Γ) k = ∑ p, (r ᵥ* c j) p * Γ p k from rfl]
  ring
theorem w972899 {N : ℕ} {a b : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} {g g' : Matrix (Fin N) (Fin N) ℂ} (u : IsUnit g.det)
    (h : ∀ x, g * a x = b (g *ᵥ x) * g) (h' : ∀ x, g' * a x = b (g' *ᵥ x) * g') (x) :
    g' * g⁻¹ * b x = b ((g' * g⁻¹) *ᵥ x) * (g' * g⁻¹) := by
  have := h (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec] at this
  rw [← mulVec_mulVec, ← mul_assoc, ← h', ← mul_nonsing_inv_cancel_right g (b x) u, ← this]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
open MvPolynomial in
theorem w206444 {A B : Type} [CommRing A] [CommRing B] [Nontrivial B] {N N' : ℕ} (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B)
    (Q : MvPolynomial (Fin N) A) : (eval₂ (C.comp φ) (g.map C *ᵥ X) Q : MvPolynomial (Fin N') B).totalDegree ≤ Q.totalDegree := by
  have l : ∀ i, ((g.map C *ᵥ X : Fin N → MvPolynomial (Fin N') B) i).totalDegree ≤ 1 := fun i =>
    totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by simp)
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, totalDegree_C, zero_add]
  exact ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (l i)).trans_eq (mul_one _)))).trans (le_totalDegree hm)
open MvPolynomial in
theorem w346803 {A : Type} [CommRing A] {N N' : ℕ} (φ : A →+* ℂ) (g : Matrix (Fin N) (Fin N') ℂ) (Q : MvPolynomial (Fin N) A) (x) :
    eval x (eval₂ (C.comp φ) (g.map C *ᵥ X) Q : MvPolynomial (Fin N') ℂ) = eval (g *ᵥ x) (MvPolynomial.map φ Q) := by
  rw [eval₂_comp_left, eval_map]
  congr 1
  · ext; simp
  · ext; simp [mulVec, dotProduct]
theorem w368920 {B B' U : Type} [CommRing B] [CommRing B'] [CommRing U] [Algebra B B'] (x : B) [IsLocalization.Away x B'] (ι : B' →+* U)
    (h : (ι.comp (algebraMap B B')).Etale) : ι.Etale := by
  let := ι.toAlgebra
  let := (ι.comp (algebraMap B B')).toAlgebra
  have : IsScalarTower B B' U := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale B U := h
  have : Algebra.Etale B B' := .of_isLocalizationAway x
  exact Algebra.Etale.of_restrictScalars B B' U
theorem w756643 {σ B : Type} [Finite σ] [CommRing B] {ρ : σ → B} (h : Subring.closure (Set.range ρ) = ⊤) : IsJacobsonRing B := by
  have : Algebra.FiniteType ℤ B := ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range ρ, top_le_iff.1 fun x _ => by
    rw [Algebra.adjoin_int]; exact h.ge trivial⟩⟩
  have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P p => by
    rcases eq_or_ne P ⊥ with rfl | n
    · refine le_bot_iff.1 fun x m => Ideal.mem_bot.2 ?_
      rcases Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 m x) with e | e <;> nlinarith [mul_self_nonneg x]
    · have := p.isMaximal n
      exact Ideal.jacobson_eq_self_of_isMaximal
  exact isJacobsonRing_of_finiteType (A := ℤ)
theorem w739387 {ζ : ℂ} (h : IsIntegral ℤ ζ) {n B : ℕ} (b : 1 ≤ B) (hn : Module.finrank ℚ ℚ⟮ζ⟯ ≤ n)
    (hB : ∀ σ : ℚ⟮ζ⟯ →ₐ[ℚ] ℂ, ‖σ (AdjoinSimple.gen ℚ ζ)‖ ≤ B) : ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ (((2 * B) ^ 2) ^ n) ^ n ∧
      ∀ a ∈ ℚ⟮ζ⟯, IsIntegral ℤ a → d * a ∈ Subring.closure {ζ} := by
  have q : IsIntegral ℚ ζ := h.tower_top
  have := adjoin.finiteDimensional q
  let p := adjoin.powerBasis q
  have v := fun a : ℚ⟮ζ⟯ => isIntegral_algHom_iff (ℚ⟮ζ⟯.val.restrictScalars ℤ) ℚ⟮ζ⟯.val.injective (x := a)
  have g : IsIntegral ℤ p.gen := (v _).1 h
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.discr_isIntegral ℚ (b := p.basis) fun i => by
    rw [p.basis_eq_pow]; exact g.pow _)
  refine ⟨d, fun z => Algebra.discr_not_zero_of_basis ℚ p.basis (by rw [← hd, z, map_zero]), ?_, fun a m i => ?_⟩
  · have e := congrArg norm (Algebra.discr_powerBasis_eq_prod ℚ ℂ p (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, AlgHom.card, p.finrank])))
    rw [← hd, eq_intCast, map_intCast, Complex.norm_intCast, norm_prod] at e
    rw [p.finrank] at hn
    have b' : (1 : ℝ) ≤ B := Nat.one_le_cast.2 b
    have o : (1 : ℝ) ≤ (2 * B) ^ 2 := one_le_pow₀ (by linarith)
    have k : ∀ (s : Finset (Fin p.dim)) (f : Fin p.dim → ℂ) (c : ℝ), 1 ≤ c → (∀ i, ‖f i‖ ≤ c) → ∏ i ∈ s, ‖f i‖ ≤ c ^ n :=
      fun s f c c1 l => (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => l i).trans (by
        rw [Finset.prod_const]; exact pow_le_pow_right₀ c1 ((s.card_le_univ.trans_eq (Fintype.card_fin _)).trans hn))
    rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs]
    push_cast
    refine e.trans_le (k _ _ _ (one_le_pow₀ o) fun i => (norm_prod _ _).trans_le (k _ _ _ o fun j => ?_))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_of_le (hB _) (hB _)).trans_eq (two_mul _).symm) 2
  · have := Algebra.discr_mul_isIntegral_mem_adjoin ℚ g ((v ⟨a, m⟩).1 i)
    rw [← hd, Algebra.adjoin_int] at this
    have := Subring.mem_map.2 ⟨_, this, (rfl : ℚ⟮ζ⟯.val.toRingHom _ = _)⟩
    rw [RingHom.map_closure, Set.image_singleton] at this
    simpa [Algebra.smul_def, p] using this
end w399838.C.w703395
