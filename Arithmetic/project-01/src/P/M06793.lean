import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.w592723
open Matrix Set
section
variable {A : Type} [CommRing A] {p m r : ℕ}
theorem w842413 (π : (Fin m → Fin p) → A) (w : Fin m → Fin r → A) (u : Fin r → Fin p → A) :
    ∑ I, π I * ∏ s, ∑ b, w s b * u b (I s) = ∑ B : Fin m → Fin r, (∏ s, w s (B s)) * ∑ I, π I * ∏ s, u (B s) (I s) := by
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem w003730 (π : (Fin m → Fin p) → A) (v : Fin (r * m) → Fin p → A) :
    ∑ I : Fin (r * m) → Fin p, (∏ ν, π fun s => I (finProdFinEquiv (ν, s))) * ∏ s, v s (I s) = ∏ ν, ∑ I, π I * ∏ s, v (finProdFinEquiv (ν, s)) (I s) := by
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  refine Fintype.sum_equiv ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) _ _ fun I => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl
end
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem w749342 [CharZero K] [FiniteDimensional K L] {x : L} (x0 : x ≠ 0) : ∃ r, Algebra.trace K L (x ^ (r + 1)) ≠ 0 := by
  by_contra! h
  have z : ∀ q : Polynomial K, Algebra.trace K L (Polynomial.aeval x q * x) = 0 := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_zero]
    | monomial n a => rw [Polynomial.aeval_monomial, mul_assoc, ← pow_succ, ← Algebra.smul_def, map_smul, h, smul_zero]
  have e := (congrArg (Algebra.trace K L) (minpoly.aeval K x)).trans (map_zero _)
  rw [← Polynomial.divX_mul_X_add (minpoly K x), map_add, map_mul, Polynomial.aeval_X, map_add, z, zero_add, Polynomial.aeval_C, Algebra.trace_algebraMap,
    nsmul_eq_mul] at e
  exact mul_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K x) x0) e
theorem conj [CharZero K] [IsAlgClosed L] [Normal K L] {ι : Type} [Finite ι] (π : ι → L) {i : ι} (h : π i ≠ 0) : ∃ (J : Type) (_ : Fintype J) (σ : J → L →ₐ[K] L) (r : ℕ),
    (∀ X : Fin (r + 1) → ι, ∃ y, algebraMap K L y = ∑ j, σ j (∏ ν, π (X ν))) ∧ ∑ j, σ j (π i ^ (r + 1)) ≠ 0 := by
  let E := IntermediateField.adjoin K (range π)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let ρ : ι → E := fun i => ⟨π i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have e : ∀ x : E, algebraMap K L (Algebra.trace K E x) = ∑ σ : E →ₐ[K] L, σ.liftNormal L (algebraMap E L x) := fun x =>
    (trace_eq_sum_embeddings L).trans (Finset.sum_congr rfl fun σ _ => (σ.liftNormal_commutes L x).symm)
  obtain ⟨r, hr⟩ := w749342 (K := K) (x := ρ i) fun z => h (congrArg Subtype.val z)
  refine ⟨E →ₐ[K] L, inferInstance, fun σ => σ.liftNormal L, r, fun X => ⟨_, (e (∏ ν, ρ (X ν))).trans ?_⟩, fun z => hr ((map_eq_zero (algebraMap K L)).1 ((e _).trans ?_))⟩
  · rw [map_prod (algebraMap E L)]
    rfl
  · rw [map_pow (algebraMap E L)]
    exact z
theorem v761929 {V J : Type} [AddCommGroup V] [Module K V] (j₀ : J) {p : ℕ} (O : ValuationSubring K) (O' : J → ValuationSubring L) (q : J → ℕ)
    (f : (Σ j, Fin (q j)) → V →ₗ[K] K) (g : Fin p → V →ₗ[K] K) (c : ∀ j, Fin p → Fin (q j) → L) (M M' : J → Matrix (Fin p) (Fin p) L)
    (up : ∀ j, ∀ x ∈ O, algebraMap K L x ∈ O' j) (inv : ∀ j, M' j * (M j)ᵀ = 1) (hc : ∀ j b i, c j b i ∈ O' j)
    (h : ∀ x j b, ∑ a, M j b a * algebraMap K L (g a x) = ∑ i, c j b i * algebraMap K L (f ⟨j, i⟩ x))
    (bs : ∃ (r : ℕ) (e : Fin r → Σ j, Fin (q j)) (D : Fin r → V), (∀ i l, f i (D l) ∈ O) ∧ ∀ x i, f i (x - ∑ l, f (e l) x • D l) = 0) :
    ∃ (r : ℕ) (e : Fin r → Σ j, Fin (q j)) (t : Fin p → Fin r → K), (∀ x a, g a x = ∑ l, t a l * f (e l) x) ∧
      ∀ j l, ∃ w : Fin p → L, (∀ b, w b ∈ O' j) ∧ ∀ a, algebraMap K L (t a l) = ∑ b, w b * M' j b a := by
  obtain ⟨r, e, D, hO, h0⟩ := bs
  have k : ∀ x j a, algebraMap K L (g a x) = ∑ b, (∑ i, c j b i * algebraMap K L (f ⟨j, i⟩ x)) * M' j b a := fun x j a => by
    have := congrFun (vecMul_vecMul (fun a => algebraMap K L (g a x)) (M j)ᵀ (M' j)) a
    rw [mul_eq_one_comm.1 (inv j), vecMul_one, vecMul_transpose] at this
    simp only [← h x j]
    exact this.symm
  refine ⟨r, e, fun a l => g a (D l), fun x a => ?_, fun j l => ⟨_, fun b => sum_mem fun i _ => mul_mem (hc j b i) (up j _ (hO _ _)), k (D l) j⟩⟩
  have := k (x - ∑ l, f (e l) x • D l) j₀ a
  simp only [h0, map_zero, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [map_eq_zero, map_sub, sub_eq_zero, map_sum] at this
  simpa only [map_smul, smul_eq_mul, mul_comm] using this
end w675311.w592723
