import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w123324
open Matrix
variable {n : ℕ}
theorem w146599 {R : Type} [Ring R] [Algebra ℤ R] {a b : R} (h : a * b = b * a) (p : IsIntegral ℤ a) (q : IsIntegral ℤ b) :
    IsIntegral ℤ (a - b) := by
  let := Algebra.adjoinCommRingOfComm ℤ (s := {a, b}) (by rintro _ (rfl | rfl) _ (rfl | rfl) _; exacts [rfl, h, h.symm, rfl])
  have f := fun x => isIntegral_algHom_iff (Algebra.adjoin ℤ {a, b}).val Subtype.val_injective (x := x)
  exact (f (⟨a, Algebra.subset_adjoin (by simp)⟩ - ⟨b, Algebra.subset_adjoin (by simp)⟩)).2 (((f ⟨a, _⟩).1 p).sub ((f ⟨b, _⟩).1 q))
theorem w216860 {A : Matrix (Fin n) (Fin n) ℚ} (h : IsIntegral ℤ A) : ∃ t : ℤ, (t : ℚ) = A.trace := by
  refine IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom Rat.cast_injective).1 ?_)
  obtain ⟨f, m, e⟩ := h.map (Rat.castHom ℂ).toIntAlgHom.mapMatrix
  rw [show (Rat.castHom ℂ).toIntAlgHom A.trace = ((Rat.castHom ℂ).toIntAlgHom.mapMatrix A).trace by simp [trace],
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun x a => ⟨f, m, ?_⟩
  have := spectrum.subset_polynomial_aeval _ (f.map (algebraMap ℤ ℂ))
    ⟨x, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots a), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, e, spectrum.mem_iff, sub_zero] at this
  by_contra c
  exact this ((Ne.isUnit (by rwa [← Polynomial.eval_map] at c)).map _)
open scoped MatrixOrder in
theorem w379283 {P z : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) (s : zᵀ * P = P * z) (o : z ≠ 0) : 0 < (z * z).trace := by
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  have e : (b.1 * z * b⁻¹.1)ᴴ * (b.1 * z * b⁻¹.1) = b.1 * (z * z) * b⁻¹.1 := by
    have : star b⁻¹.1 * star b.1 = 1 := by rw [← star_mul, b.mul_inv, star_one]
    calc _ = star b⁻¹.1 * (zᵀ * (star b.1 * b.1)) * z * b⁻¹.1 := by
          simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_mul, mul_assoc]
      _ = _ := by rw [s, ← mul_assoc, ← mul_assoc, this, one_mul, mul_assoc b.1]
  rw [← trace_units_conj b, ← e]
  refine (posSemidef_conjTranspose_mul_self _).trace_nonneg.lt_of_ne' fun c => o ?_
  simpa only [Units.mul_left_eq_zero, Units.mul_right_eq_zero] using trace_conjTranspose_mul_self_eq_zero_iff.1 c
theorem w199536 {C : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ)} (cm : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a)
    (pos : ∀ z ∈ C, z ≠ 0 → 0 < (z * z).trace) {g : GL (Fin n) ℚ} (hg : ∀ z ∈ C, g.1 * z * g⁻¹.1 ∈ C) {p : ℕ} (w042049 : 3 ≤ p)
    {O : Subring ℚ} (hO : ∀ x ∈ O, ∀ (k : ℕ) (t : ℤ), t = p ^ k * x → ∃ s : ℤ, s = x)
    (h1 : (p : ℚ)⁻¹ • (g.1 - 1) ∈ O.matrix) (h2 : g⁻¹.1 ∈ O.matrix) : ∀ z ∈ C, g.1 * z * g⁻¹.1 = z := by
  have p0 : (3 : ℚ) ≤ p := by exact_mod_cast w042049
  have p1 : (p : ℚ) ≠ 0 := by positivity
  have nn : ∀ z ∈ C, 0 ≤ (z * z).trace := fun z a => (eq_or_ne z 0).elim (by simp +contextual) fun o => (pos z a o).le
  have w391106 : ∀ a b, (g.1 * a * g⁻¹.1 * (g.1 * b * g⁻¹.1)).trace = (a * b).trace := fun a b => by
    rw [← trace_units_conj g (a * b)]; simp only [mul_assoc, Units.inv_mul_cancel_left]
  have w662402 : ∀ z ∈ O.matrix, ∀ k : ℕ, IsIntegral ℤ ((p : ℚ) ^ k • z) → ∃ s : ℤ, s = (z * z : Matrix (Fin n) (Fin n) ℚ).trace :=
    fun z a k b => by
    obtain ⟨t, e⟩ := w216860 (b.pow 2)
    exact hO _ (sum_mem fun i _ => mul_mem a a i i) (k * 2) t (by rw [e, smul_pow, trace_smul, sq z, pow_mul, smul_eq_mul])
  have key : ∀ m : ℕ, ∀ z ∈ C, z ∈ O.matrix → ∀ k : ℕ, IsIntegral ℤ ((p : ℚ) ^ k • z) → (z * z).trace < m →
      g.1 * z * g⁻¹.1 = z := by
    intro m
    induction m with
    | zero => exact fun z a _ _ _ c => absurd (nn z a) (by simpa using c)
    | succ m ih =>
      intro z a b k c d
      obtain rfl | o := eq_or_ne z 0
      · simp
      obtain ⟨u, e⟩ : ∃ u, u = (p : ℚ)⁻¹ • (g.1 * z * g⁻¹.1 - z) := ⟨_, rfl⟩
      have e' : (p : ℚ) • u = g.1 * z * g⁻¹.1 - z := by rw [e, smul_inv_smul₀ p1]
      have u1 : u ∈ C := e ▸ C.smul_mem (sub_mem (hg z a) a) _
      have w780697 : u ∈ O.matrix := by
        convert mul_mem (sub_mem (mul_mem h1 b) (mul_mem b h1)) h2 using 1
        simp only [e, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub, mul_one, one_mul, Units.mul_inv_cancel_right]
        congr 1; abel
      have w991243 : IsIntegral ℤ ((p : ℚ) ^ (k + 1) • u) := by
        rw [pow_succ, mul_smul, e', smul_sub]
        refine w146599 (cm _ (C.smul_mem (hg z a) _) _ (C.smul_mem a _)) ?_ c
        simpa [ConjAct.units_smul_def] using c.map (MulSemiringAction.toAlgHom ℤ _ (ConjAct.toConjAct g))
      have n1 := nn _ (add_mem (hg z a) a)
      have w570428 : (p : ℚ) * (p * (u * u).trace) = ((g.1 * z * g⁻¹.1 - z) * (g.1 * z * g⁻¹.1 - z)).trace := by rw [← e']; simp
      simp only [mul_add, add_mul, trace_add, mul_sub, sub_mul, trace_sub, w391106] at n1 w570428
      obtain ⟨s, hs⟩ := w662402 z b k c
      obtain ⟨t, ht⟩ := w662402 u w780697 _ w991243
      have w074350 := pos z a o
      have w809400 := nn u u1
      have w888237 : (u * u).trace < (z * z).trace := by nlinarith [mul_nonneg w809400 (show (0 : ℚ) ≤ p * p - 9 by nlinarith)]
      have f := ih u u1 w780697 _ w991243 (by rw [← ht]; rw [← hs, ← ht] at w888237; rw [← hs] at d; norm_cast at *; omega)
      rw [← sub_eq_zero, ← e']
      by_contra w
      have := pos u u1 (by rintro rfl; simp at w)
      have t0 : (u * ((p : ℚ) • u)).trace = 0 := by rw [e', mul_sub, trace_sub, ← w391106 u z, f, sub_self]
      rw [mul_smul_comm, trace_smul, smul_eq_mul] at t0
      exact (mul_pos (by positivity) this).ne' t0
  intro z a
  have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have e : (z.den : ℚ) • z = z.num.map Int.cast := by ext i j; rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, mul_div_cancel₀ _ d]; rfl
  obtain ⟨m, hm⟩ := exists_nat_gt (((z.den : ℚ) • z) * ((z.den : ℚ) • z)).trace
  have := key m _ (C.smul_mem a _) (e ▸ fun i j => intCast_mem O _) 0
    (by rw [pow_zero, one_smul, e]; exact z.num.isIntegral.map (Int.castRingHom ℚ).toIntAlgHom.mapMatrix) hm
  rwa [mul_smul_comm, smul_mul_assoc, smul_right_inj d] at this
variable {p : ℕ} [Fact p.Prime]
theorem w993876 {x : ℚ} (h : ‖(x : ℚ_[p])‖ ≤ 1) : p.Coprime x.den :=
  Padic.norm_natCast_eq_one_iff.1 (by simpa using PadicInt.isUnit_iff.1 (PadicInt.isUnit_den x h))
theorem w873033 {M : ℕ} (h : 0 < M) : ‖(M : ℚ_[p])‖ = ((p : ℝ) ^ M.factorization p)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, zpow_natCast]
theorem w285094 {M : ℕ} (h : 0 < M) : 0 < ‖(M : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast h.ne')
theorem w539718 (M : ℕ) : ‖(M : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) M
theorem w709720 {M N : ℕ} (h : M ∣ N) : ‖(N : ℚ_[p])‖ ≤ ‖(M : ℚ_[p])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (w539718 k)
theorem w793917 (x : ℚ) (h : x ∈ (PadicInt.subring p).comap (Rat.castHom ℚ_[p])) (k : ℕ) (t : ℤ) (e : (t : ℚ) = p ^ k * x) :
    ∃ s : ℤ, s = x := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).1 (((w993876 h).pow_left k).symm.eq_one_of_dvd ?_)⟩
  have : x = Rat.divInt t (p ^ k : ℕ) := by
    rw [Rat.divInt_eq_div, e]; push_cast; rw [mul_div_cancel_left₀ _ (pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  exact_mod_cast this ▸ Rat.den_dvd t (p ^ k : ℕ)
open scoped Matrix.Norms.Operator in
theorem w244202 (δ : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Fin n → ℝ) (h : ∀ t : ℝ, Φ (NormedSpace.exp (t • δ)) = 0) :
    Φ δ = 0 := by
  have := Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' δ (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at this
  exact this.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall h))
end w581521.w608183.w123324
