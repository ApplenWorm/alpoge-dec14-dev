import Mathlib

noncomputable section

open MvPolynomial

namespace w675311.w230706
variable {k E R : Type} [Field k] [Field E] [Field R] [Algebra k E] [Algebra E R] {N : ℕ}

theorem co {σ : Type} (δ : Derivation k E E) (F : MvPolynomial σ E) (β : σ →₀ ℕ) :
    (∑ α ∈ F.support, monomial α (δ (F.coeff α))).coeff β = δ (F.coeff β) := by
  classical
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem hom {δ : Derivation k E E} {f g : MvPolynomial (Fin N) E} {m : ℕ} (h : ∀ α, g.coeff α = δ (f.coeff α)) (hf : f.IsHomogeneous m) :
    g.IsHomogeneous m := fun α e => hf fun z => e (by rw [h, z, map_zero])

variable [Algebra k R] {δ : Derivation k E E} {D : Derivation k R R}

theorem w107538 (hD : ∀ c, D (algebraMap E R c) = algebraMap E R (δ c)) (x : Fin N → R) (f : MvPolynomial (Fin N) E) : ∀ g : MvPolynomial (Fin N) E,
    (∀ α, g.coeff α = δ (f.coeff α)) → D (aeval x f) = aeval x g + ∑ i, aeval x (pderiv i f) * D (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro g h
    have : g = C (δ c) := MvPolynomial.ext _ _ fun α => by rw [h, coeff_C, coeff_C, apply_ite δ, map_zero]
    simp [this, hD]
  | add p q hp hq =>
    intro g h
    obtain ⟨p', f670928⟩ : ∃ p' : MvPolynomial (Fin N) E, ∀ α, p'.coeff α = δ (p.coeff α) := ⟨_, co δ p⟩
    obtain ⟨q', eq⟩ : ∃ q' : MvPolynomial (Fin N) E, ∀ α, q'.coeff α = δ (q.coeff α) := ⟨_, co δ q⟩
    have : g = p' + q' := MvPolynomial.ext _ _ fun α => by simp [h, f670928, eq]
    rw [this, map_add, map_add, hp _ f670928, hq _ eq, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    intro g h
    obtain ⟨p', f670928⟩ : ∃ p' : MvPolynomial (Fin N) E, ∀ α, p'.coeff α = δ (p.coeff α) := ⟨_, co δ p⟩
    have : g = p' * X j := MvPolynomial.ext _ _ fun α => by rw [h, coeff_mul_X', coeff_mul_X', apply_ite δ, map_zero, f670928]
    have e : ∀ i, aeval x (pderiv i (p * X j)) * D (x i) = x j * (aeval x (pderiv i p) * D (x i)) + if j = i then aeval x p * D (x i) else 0 := fun i => by
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp <;> ring
    rw [this, map_mul, Derivation.leibniz, map_mul, hp _ f670928, aeval_X]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_eq_mul]
    ring

theorem v537254 [CharZero R] (hD : ∀ c, D (algebraMap E R c) = algebraMap E R (δ c)) (x x' : Fin N → R) (hx : ∀ i, D (x i) = 0) (K : ℕ) (ν : R)
    (h1 : ∀ f' : MvPolynomial (Fin N) E, f'.IsHomogeneous (K + 2) → ∃ f : MvPolynomial (Fin N) E, f.IsHomogeneous (K + 2) ∧ aeval x f = aeval x' f' * ν)
    (h2 : ∀ f : MvPolynomial (Fin N) E, f.IsHomogeneous (K + 2) → ∃ f' : MvPolynomial (Fin N) E, f'.IsHomogeneous (K + 2) ∧ aeval x' f' = aeval x f * ν⁻¹) (w095620 : ν ≠ 0) :
    ∃ μ : R, ∀ i l, ∃ g : MvPolynomial (Fin N) E, g.IsHomogeneous (K + 2 + 1) ∧ aeval x' g = -(x' l ^ (K + 2) * (D (x' i) + μ * x' i)) := by
  have T : ∀ f' : MvPolynomial (Fin N) E, f'.IsHomogeneous (K + 2) → ∃ f : MvPolynomial (Fin N) E, f.IsHomogeneous (K + 2) ∧
      aeval x' f = D (aeval x' f') + D ν / ν * aeval x' f' := fun f' h => by
    obtain ⟨f, hf, e⟩ := h1 f' h
    obtain ⟨g, hg, e'⟩ := h2 _ (hom (co δ f) hf)
    have := w107538 hD x f _ (co δ f)
    simp only [hx, mul_zero, Finset.sum_const_zero, add_zero] at this
    refine ⟨g, hg, ?_⟩
    rw [e', ← this, e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨D ν / ν / (K + 2), fun i l => ?_⟩
  obtain ⟨A, hA, eA⟩ := T (X l ^ (K + 2)) (isHomogeneous_X_pow l _)
  obtain ⟨B, hB, eB⟩ := T (X l ^ (K + 1) * X i) ((isHomogeneous_X_pow l _).mul (isHomogeneous_X E i))
  refine ⟨C ((K + 1 : E) / (K + 2)) * (A * X i) - B * X l, ((hA.mul (isHomogeneous_X E i)).C_mul _).sub (hB.mul (isHomogeneous_X E l)), ?_⟩
  have : (K + 2 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (K + 1)
  simp only [map_sub, map_mul, eA, eB, aeval_X, aeval_C, map_pow, map_div₀, map_add, map_natCast, map_one, map_ofNat, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_zero]
  generalize D ν / ν = ρ
  field_simp
  ring

theorem v062926 [IsScalarTower k E R] {n : ℕ} (hD : ∀ c, D (algebraMap E R c) = algebraMap E R (δ c)) (z : Fin n → R) (D' : Fin n → Derivation E R R)
    (h : ∀ a b, D' a (z b) = if a = b then 1 else 0) :
    ∃ D₂ : Derivation k R R, (∀ c, D₂ (algebraMap E R c) = algebraMap E R (δ c)) ∧ ∀ j, D₂ (z j) = 0 := by
  have w537118 : ∀ y, (∑ i, D (z i) • (D' i).restrictScalars k) y = ∑ i, D (z i) * D' i y := fun y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  refine ⟨D - ∑ i, D (z i) • (D' i).restrictScalars k, fun c => ?_, fun j => ?_⟩
  · simp [w537118, hD]
  · simp [w537118, h]

theorem v761359 (hD : ∀ c, D (algebraMap E R c) = algebraMap E R (δ c)) (x : Fin N → R) {f g : MvPolynomial (Fin N) E} {d : ℕ} (h : f.IsHomogeneous d)
    (cf : ∀ α, g.coeff α = δ (f.coeff α)) (z : aeval x f = 0) (m : Fin N) (K : ℕ) (μ : R) (q : Fin N → MvPolynomial (Fin N) E)
    (eq : ∀ i, aeval x (q i) = -(x m ^ K * (D (x i) + μ * x i))) : aeval x (∑ i, pderiv i f * q i - X m ^ K * g) = 0 := by
  have e1 := w107538 hD x _ _ cf
  have e2 := congrArg (aeval x) h.sum_X_mul_pderiv
  rw [z, map_zero] at e1
  simp only [map_sum, map_mul, aeval_X, map_nsmul, z, smul_zero] at e2
  simp only [map_sub, map_mul, map_pow, aeval_X, eq, map_sum]
  have w694113 : ∑ i, aeval x (pderiv i f) * -(x m ^ K * (D (x i) + μ * x i)) = -x m ^ K *
      (∑ i, aeval x (pderiv i f) * D (x i) + μ * ∑ i, x i * aeval x (pderiv i f)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [w694113, e2]
  linear_combination x m ^ K * e1

end w675311.w230706

namespace w675311.w230706
variable {R : Type} [Field R]

theorem v759039 (O : ValuationSubring R) {g w w' j : R} {m : ℕ} (e : w' = j * w) (h : O.valuation g ≤ 1 * O.valuation w ^ m) :
    O.valuation (g * j ^ m) ≤ 1 * O.valuation w' ^ m := by
  rw [one_mul] at h ⊢
  rw [e, map_mul, map_mul, map_pow, mul_pow, mul_comm]
  exact mul_le_mul_right h _

theorem w095070 {N n : ℕ} (w : Fin n → Fin N → R) (S : Fin n → Fin N) (d0 : (Matrix.of fun i j => w i (S j)).det ≠ 0) (y : Fin N → R)
    (h : y ∈ Submodule.span R (Set.range w)) (z : ∀ j, y (S j) = 0) : y = 0 := by
  obtain ⟨τ, hτ⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h
  have : τ = 0 := Matrix.eq_zero_of_vecMul_eq_zero d0 (funext fun j => by
    have := congrFun hτ (S j)
    rw [Finset.sum_apply] at this
    exact this.trans (z j))
  rw [← hτ, this]
  simp

theorem v308409 (j c c' : R) (a t : ℕ) : (j⁻¹ ^ a * c' / c) ^ t = ((j ^ a * c / c') ^ t)⁻¹ := by
  rw [← inv_pow, inv_pow j, inv_div, div_mul_eq_div_div, div_eq_mul_inv c', mul_comm c']

end w675311.w230706
