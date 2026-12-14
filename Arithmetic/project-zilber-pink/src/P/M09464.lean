import P.M54073
import P.M45843

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w209888.v511044
open MvPolynomial
open scoped Polynomial

variable {σ τ F R R' : Type} [Field F] [Algebra ℂ F] [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
abbrev w387077 (y : σ → R) (u : R) : Prop := (aeval (R := ℂ) y).toRingHom.IsIntegralElem u
theorem v284890 (ψ : R →ₐ[ℂ] R') (x : σ → R) (u : R) (P : (MvPolynomial σ ℂ)[X]) :
    ψ (P.eval₂ (aeval x).toRingHom u) = P.eval₂ (aeval fun i => ψ (x i)).toRingHom (ψ u) :=
  (Polynomial.hom_eval₂ P _ ψ.toRingHom u).trans (congrArg (P.eval₂ · _) (RingHom.ext (comp_aeval_apply x ψ)))
theorem w069928 (y : σ → R) {u : R} (P : MvPolynomial σ ℂ) (e : aeval y P = u) : w387077 y u := e ▸ RingHom.isIntegralElem_map _
theorem w387077.v159054 {y : σ → R} {x : τ → R} {u : R} (h : ∀ i, w387077 y (x i)) (k : w387077 x u) : w387077 y u := by
  let _ := (aeval (R := ℂ) y).toRingHom.toAlgebra
  have m : ∀ P : MvPolynomial τ ℂ, (aeval x).toRingHom P ∈ integralClosure (MvPolynomial σ ℂ) R := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact w069928 y (C c) (by simp)
    | add P Q a b => rw [map_add]; exact add_mem a b
    | mul_X P i a => rw [map_mul]; exact mul_mem a (by simpa using! h i)
  obtain ⟨p, a, e⟩ := k
  exact isIntegral_trans (A := integralClosure (MvPolynomial σ ℂ) R) u
    ⟨p.map ((aeval x).toRingHom.codRestrict _ m), a.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
theorem w240676 {n d : ℕ} (x : Fin (n + 1) → F) {P : MvPolynomial (Fin (n + 1)) ℂ} (h : P.IsHomogeneous d) (P0 : P ≠ 0)
    (z : aeval x P = 0) : ∃ c : Fin n → ℂ, ∀ i, w387077 (fun j => x j.succ - c j • x 0) (x i) := by
  obtain ⟨v, w573381⟩ := E.w582454.v559849 (mul_ne_zero (X_ne_zero 0) P0)
  rw [map_mul, aeval_X, mul_ne_zero_iff] at w573381
  obtain ⟨c, c0, c1⟩ : ∃ c : Fin (n + 1) → ℂ, c 0 = 1 ∧ aeval c P ≠ 0 :=
    ⟨_, mul_inv_cancel₀ w573381.1, (w942729 h v (v 0)⁻¹).trans_ne (mul_ne_zero w573381.2 (pow_ne_zero _ (inv_ne_zero w573381.1)))⟩
  have k : w387077 (fun j : Fin n => x j.succ - c j.succ • x 0) (x 0) := by
    rcases eq_or_ne (x 0) 0 with e | e
    · exact w069928 _ 0 ((map_zero _).trans e.symm)
    obtain ⟨Q, hQ⟩ : ∃ Q : (MvPolynomial (Fin n) ℂ)[X], ∀ (R : Type) [CommRing R] [Algebra ℂ R] (y : Fin n → R) (t : R),
        Q.eval₂ (aeval y).toRingHom t = (aeval c P)⁻¹ • aeval (fun i => algebraMap ℂ R (c i) + (Fin.cons 0 y : Fin (n + 1) → R) i * t) P :=
      ⟨(aeval c P)⁻¹ • aeval (fun i => algebraMap ℂ _ (c i) + Polynomial.C ((Fin.cons 0 X : Fin (n + 1) → _) i) * Polynomial.X) P,
        fun R _ _ y t => (map_smul (Polynomial.aevalTower (aeval y) t) _ _).trans (congrArg _ ((comp_aeval_apply _ _ _).trans
          (congrArg (aeval · P) (funext fun i => by
            rw [map_add, AlgHom.commutes, map_mul, Polynomial.aevalTower_C, Polynomial.aevalTower_X]
            cases i using Fin.cases <;> simp))))⟩
    have q : Q.coeff 0 = 1 := by
      have := hQ (MvPolynomial (Fin n) ℂ) X 0
      simp only [mul_zero, add_zero, Polynomial.eval₂_at_zero, aeval_X_left, Algebra.smul_def] at this
      exact this.trans ((congrArg _ (aeval_algebraMap_apply _ c P)).trans (by rw [← map_mul, inv_mul_cancel₀ c1, map_one]))
    let _ := invertibleOfNonzero (inv_ne_zero e)
    refine ⟨Q.reverse, Q.reverse_leadingCoeff.trans ((Polynomial.trailingCoeff_eq_coeff_zero (q.trans_ne one_ne_zero)).trans q),
      .trans (by rw [invOf_eq_inv, inv_inv]) ((Polynomial.eval₂_reverse_eq_zero_iff _ (x 0)⁻¹ Q).2 ?_)⟩
    rw [hQ, show (fun i => _) = fun i => x i * (x 0)⁻¹ from funext fun i => by
      cases i using Fin.cases <;> simp [c0, e, Algebra.smul_def, sub_mul], w942729 h, z, zero_mul, smul_zero]
  refine ⟨fun j => c j.succ, Fin.cases k fun j => ?_⟩
  have := (w069928 _ (X j) (aeval_X _ j)).add _ ((w069928 _ (C (c j.succ)) (aeval_C _ _)).mul _ k)
  rwa [← Algebra.smul_def, sub_add_cancel] at this
theorem w917220 (Γ : R →ₐ[ℂ] R') (t : R') (ξ : σ → R) {P : MvPolynomial σ ℂ} {d : ℕ} (h : P.IsHomogeneous d) :
    aeval (fun i => Γ (ξ i) * t) P = Γ (aeval ξ P) * t ^ d := by rw [w942729 h, comp_aeval_apply]
def w062698 (Γ : R →ₐ[ℂ] F) (t : F) : Prop := ∀ p : R[X], Polynomial.aevalTower Γ t p = 0 ↔ ∀ d, Γ (p.coeff d) = 0
theorem w636601 (Γ : R →ₐ[ℂ] R') (t : R') (ξ : σ → R) (P : MvPolynomial σ ℂ) : Polynomial.aevalTower Γ t
    (aeval (fun i => Polynomial.C (ξ i) * Polynomial.X) P) = aeval (fun i => Γ (ξ i) * t) P := by simp [comp_aeval_apply]
theorem wt {Γ : R →ₐ[ℂ] F} {t : F} (T : w062698 Γ t) {ξ : σ → R} {u : R} {k : ℕ} (h : w387077 (fun i => Γ (ξ i) * t) (Γ u * t ^ k)) :
    E.w654877 (aeval (R := ℂ) fun i => Γ (ξ i) * t).toRingHom k (Γ u * t ^ k) := by
  obtain ⟨p, m, e⟩ := h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ_comm, Finset.sum_range, m.coeff_natDegree, map_one, one_mul] at e
  generalize p.natDegree = n at e
  have a : ∀ i : Fin n, k * n = k * (n - i) + k * i := fun i => by rw [← mul_add, Nat.sub_add_cancel i.2.le]
  have := (T (Polynomial.C (u ^ n) * Polynomial.X ^ (k * n) + ∑ i : Fin n, aeval (fun i => Polynomial.C (ξ i) * Polynomial.X)
    (p.coeff i) * Polynomial.X ^ (k * i) * Polynomial.C (u ^ (i : ℕ)))).1 (.trans (by
      simp only [map_add, map_sum, map_mul, map_pow, w636601, Polynomial.aevalTower_C, Polynomial.aevalTower_X, mul_pow, pow_mul,
        mul_assoc, mul_comm (Γ u ^ _)]
      rfl) e) (k * n)
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.finsetSum_coeff, map_add, map_sum] at this
  refine ⟨n, fun i => homogeneousComponent (k * (n - i)) (p.coeff i), fun i => homogeneousComponent_isHomogeneous _ _,
    .trans ?_ (mul_eq_zero_of_left this (t ^ (k * n)))⟩
  rw [add_mul, Finset.sum_mul, mul_pow, ← pow_mul, map_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => (congrArg (· * _) (w917220 Γ t ξ (homogeneousComponent_isHomogeneous _ _))).trans ?_)
  rw [a i, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, co, map_mul, map_pow]
  ring
theorem gen {A : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z : Set A} (G : w265480 𝓕) (h : w669487 𝓕 Z) : ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F)
    (Γ : (A → ℂ) →ₐ[ℂ] F) (t : F), w062698 Γ t ∧ (∀ f, (∀ y ∈ Z, f y = 0) → Γ f = 0) ∧ ∀ k, ∀ f ∈ 𝓕 k, Γ f = 0 → ∀ y ∈ Z, f y = 0 := by
  obtain ⟨P, _, a, b⟩ := (RingHom.ker (Pi.ringHom fun y : Z => Pi.evalRingHom (fun _ : A => ℂ) y)).exists_le_prime_disjoint
    ⟨⟨{f | (∃ k, f ∈ 𝓕 k) ∧ ¬ ∀ y ∈ Z, f y = 0}, fun ⟨⟨j, a⟩, a'⟩ ⟨⟨k, b⟩, b'⟩ => ⟨⟨_, G.mul j k _ a _ b⟩,
      fun z => (h.2 j k _ a _ b z).elim a' b'⟩⟩, ⟨0, G.w220534 1⟩, fun z => h.1.elim fun y m => one_ne_zero (z y m)⟩
    (Set.disjoint_left.2 fun f m n => n.2 fun y u => congrFun m ⟨y, u⟩)
  let φ := IsScalarTower.toAlgHom ℂ ((A → ℂ) ⧸ P)[X] (FractionRing ((A → ℂ) ⧸ P)[X])
  have i := fun x => map_eq_zero_iff φ (IsFractionRing.injective _ _) (x := x)
  have k : ∀ f, φ.comp (Polynomial.CAlgHom.comp (Ideal.Quotient.mkₐ ℂ P)) f = 0 ↔ Ideal.Quotient.mk P f = 0 := fun f =>
    (i _).trans Polynomial.C_eq_zero
  refine ⟨_, inferInstance, inferInstance, φ.comp (Polynomial.CAlgHom.comp (Ideal.Quotient.mkₐ ℂ P)), φ .X, fun p => ?_,
    fun f z => (k f).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a (funext fun y => z y y.2))), fun j f m z => by_contra fun n =>
      Set.disjoint_left.1 b (Ideal.Quotient.eq_zero_iff_mem.1 ((k f).1 z)) ⟨⟨j, m⟩, n⟩⟩
  simp only [k, ← Polynomial.coeff_map]
  exact (Polynomial.hom_eval₂ p (Polynomial.C.comp (Ideal.Quotient.mk P)) φ.toRingHom .X).congr_left.symm.trans
    ((i _).trans Polynomial.ext_iff)
theorem v157470 (N k n : ℕ) : N * (k + 1) ^ n ≤ n.factorial * (N * (k + n).choose n) := by
  rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
open Filter in
theorem v054060 {N M w c e : ℕ} (h : ∀ k, N * (k + 1) ^ e ≤ M * (w * k + c) ^ e) : N ≤ M * w ^ e := by
  have := ge_of_tendsto' ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c : ℝ)).const_add (w : ℝ)).pow e
    |>.const_mul (M : ℝ)) (b := (N : ℝ)) fun k => le_of_mul_le_mul_right (a := ((k : ℝ) + 1) ^ e) (by
      rw [mul_assoc, ← mul_pow, add_mul, mul_assoc, one_div_mul_cancel (by positivity), mul_one]
      exact_mod_cast (h k).trans (by gcongr; omega)) (by positivity)
  rw [mul_zero, add_zero] at this
  exact_mod_cast this

end w581521.w209888.v511044
