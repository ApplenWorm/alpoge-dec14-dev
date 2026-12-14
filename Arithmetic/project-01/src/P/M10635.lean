import Mathlib
set_option autoImplicit false

namespace w675311.C.w979360
open MvPolynomial Matrix
variable {k R : Type} [Field k] [Field R] [Algebra k R] {N n : ℕ}

theorem w479638 {p : MvPolynomial (Fin N) k} {e : ℕ} (h : p.IsHomogeneous e) (t : R) (x : Fin N → R) : aeval (t • x) p = t ^ e * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s m => ?_
  rw [← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]

theorem w674735 {c e : ℕ} {M : Matrix (Fin c) (Fin c) (MvPolynomial (Fin N) k)} (h : ∀ i j, (M i j).IsHomogeneous e) (t : R) (x : Fin N → R) :
    aeval (t • x) M.det = t ^ (c * e) * aeval x M.det := by
  rw [AlgHom.map_det, AlgHom.map_det, mul_comm c, pow_mul, show (aeval (t • x)).mapMatrix M = t ^ e • (aeval x).mapMatrix M from
    Matrix.ext fun i j => w479638 (h i j) t x, det_smul, Fintype.card_fin]

theorem v113546 (δ : Derivation k R R) (x : Fin N → R) (p : MvPolynomial (Fin N) k) : δ (aeval x p) = ∑ i, aeval x (pderiv i p) * δ (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => simp [a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p j a => simp [a, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, mul_assoc, apply_ite]

theorem w641148 (O : ValuationSubring R) {x : Fin N → R} (h : x ≠ 0) : ∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 h
  obtain ⟨l, -, m⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (x j)) ⟨i, Finset.mem_univ i⟩
  exact ⟨l, fun z => n (by simpa [z] using m i (Finset.mem_univ i)), fun j => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (m j (Finset.mem_univ j)) zero_le)⟩

theorem v044035 {J : Type} {x : Fin N → R} {y : Fin n → R} {D : Fin n → Derivation k R R} (x0 : x ≠ 0) (top : IntermediateField.adjoin k {w | ∃ i j, w = x i / x j} = ⊤)
    (du : ∀ a b, D a (y b) = if a = b then 1 else 0) {M : J → Fin N → R} (m0 : ∀ j, ∑ i, M j i * x i = 0) (m1 : ∀ j a, ∑ i, M j i * D a (x i) = 0) :
    ∃ (ρ : (Fin (N - (n + 1)) → J) → R) (Δ : (Fin (N - (n + 1)) → Fin N) → R), ∀ κ, (∀ ι, (Matrix.of fun i j => M (ι i) (κ j)).det = ρ ι * Δ κ) ∧
      ∀ l (S : Fin n → Fin N), x l ≠ 0 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
        ∃ s : ℤˣ, x l ^ (n + 1) * (Matrix.of fun a b => D a (x (S b) / x l)).det = s * Δ κ := by
  let W : Matrix (Unit ⊕ Fin n) (Fin N) R := Matrix.of (Sum.elim (fun _ => x) fun a i => D a (x i))
  have inj : LinearMap.ker (toLin' Wᵀ) = ⊥ := LinearMap.ker_eq_bot'.2 fun v h => by
    have w537118 : ∀ w, (∑ a, v (.inr a) • D a) w = ∑ a, D a w * v (.inr a) := fun w =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := R) (M := R)) _ _) w).trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _))
    have e : ∀ i, (∑ a, v (.inr a) • D a) (x i) = -v (.inl ()) * x i := fun i => by
      have := congrFun h i
      simp [W, mulVec, dotProduct] at this
      rw [w537118]
      linear_combination this
    have z : ∀ w, (∑ a, v (.inr a) • D a) w = 0 := fun w => by
      clear w537118
      generalize ∑ a, v (.inr a) • D a = δ at e
      induction (top.ge trivial : w ∈ _) using IntermediateField.adjoin_induction with
      | mem _ h => obtain ⟨i, j, rfl⟩ := h; rw [δ.leibniz_div, e, e]; simp [mul_left_comm, mul_comm]
      | algebraMap a => exact δ.map_algebraMap a
      | add a b _ _ p q => rw [map_add, p, q, add_zero]
      | inv a _ p => rw [δ.leibniz_inv, p, smul_zero]
      | mul a b _ _ p q => rw [δ.leibniz, p, q, smul_zero, smul_zero, add_zero]
    obtain ⟨i, n⟩ := Function.ne_iff.1 x0
    funext u
    rcases u with _ | a
    · exact neg_eq_zero.1 ((mul_eq_zero.1 ((e i).symm.trans (z _))).resolve_right n)
    · simpa [du] using (w537118 _).symm.trans (z (y a))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  have q : W * (LinearMap.toMatrix' g)ᵀ = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg (fun f => (LinearMap.toMatrix' f)ᵀ) hg
  have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 inj)
  simp at le
  have cd : Fintype.card ((Unit ⊕ Fin n) ⊕ Fin (N - (n + 1))) = Fintype.card (Fin N) := by simp; omega
  have ε := Fintype.equivOfCardEq cd
  refine ⟨fun ι => ((fromCols (LinearMap.toMatrix' g)ᵀ (Matrix.of fun i j => M (ι j) i)).submatrix ε id).det,
    fun κ => ((fromRows W ((1 : Matrix _ _ R).submatrix κ id)).submatrix id ε).det, fun κ => ⟨fun ι => ?_, fun l S w702372 h => ?_⟩⟩
  · have : (W * Matrix.of fun i j => M (ι j) i) = 0 := Matrix.ext (by rintro (_ | a) j <;> simp [W, mul_apply, mul_comm _ (M _ _), m0, m1])
    rw [mul_comm, ← det_mul, submatrix_mul_equiv, submatrix_id_id, fromRows_mul_fromCols, q, this, det_fromBlocks_zero₁₂, det_one, one_mul, ← det_transpose]
    exact congrArg det (Matrix.ext fun i j => by simp [mul_apply, one_apply])
  · have b := (Fintype.bijective_iff_surjective_and_card (Sum.elim (Sum.elim (fun _ : Unit => l) S) κ)).2 ⟨fun i => by
      by_cases a : i = l
      · exact ⟨.inl (.inl ()), a.symm⟩
      by_cases b : i ∈ Set.range S
      · exact b.elim fun j e => ⟨.inl (.inr j), e⟩
      · exact ((h i).2 ⟨a, b⟩).elim fun j e => ⟨.inr j, e⟩, cd⟩
    refine ⟨_, Eq.trans ?_ (det_permute' ((Equiv.ofBijective _ b).trans ε.symm) _)⟩
    have : ((fromRows W ((1 : Matrix _ _ R).submatrix κ id)).submatrix id ε).submatrix id ((Equiv.ofBijective _ b).trans ε.symm) = fromBlocks
        (fromBlocks (Matrix.of fun _ _ => x l) 0 (Matrix.of fun a _ => D a (x l)) (x l • Matrix.of fun a b => D a (x (S b) / x l)) * fromBlocks 1 (Matrix.of fun _ b => x (S b) / x l) 0 1)
        (W.submatrix id κ) 0 1 := Matrix.ext (by
      rintro (u | i) (v | j)
      · rcases u with _ | a <;> rcases v with _ | c <;> simp [W, fromBlocks_multiply, mul_apply, mul_div_cancel₀ _ w702372]
        rw [Derivation.leibniz_div]
        simp only [smul_eq_mul]
        field_simp
        ring
      · simp
      · simpa [one_apply] using b.1.ne (a₁ := .inr i) (a₂ := .inl v) (by simp)
      · simp [one_apply, show κ i = κ j ↔ i = j from (b.1.comp Sum.inr_injective).eq_iff])
    rw [this, det_fromBlocks_zero₂₁, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul]
    simp [pow_succ', mul_assoc]
end w675311.C.w979360
