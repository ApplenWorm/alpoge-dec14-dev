import Mathlib
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

open MvPolynomial

namespace w341306.w618655.w486047
variable {n d : ℕ} {A K : Type} [CommRing A] [CommRing K]

theorem w127460 (f : A →+* K) (inj : Function.Injective f) (γ : GL (Fin n) K)
    (h : ∀ i j, γ.val i j ∈ Set.range f ∧ (γ⁻¹).val i j ∈ Set.range f) : ∃ γ' : GL (Fin n) A, γ'.val.map f = γ.val := by
  choose M hM using fun i j => (h i j).1
  choose M' hM' using fun i j => (h i j).2
  have e : (Matrix.of M).map f = γ.val := Matrix.ext hM
  have e' : (Matrix.of M').map f = (γ⁻¹).val := Matrix.ext hM'
  refine ⟨⟨Matrix.of M, Matrix.of M', Matrix.map_injective inj ?_, Matrix.map_injective inj ?_⟩, e⟩
  · show (Matrix.of M * Matrix.of M').map f = (1 : Matrix (Fin n) (Fin n) A).map f
    rw [Matrix.map_mul, e, e', γ.mul_inv, Matrix.map_one _ (map_zero f) (map_one f)]
  · show (Matrix.of M' * Matrix.of M).map f = (1 : Matrix (Fin n) (Fin n) A).map f
    rw [Matrix.map_mul, e, e', γ.inv_mul, Matrix.map_one _ (map_zero f) (map_one f)]

def v233583 (d : ℕ) (P : MvPolynomial (Fin n) K) (w : Fin n → Fin (d + 1)) : K :=
  P.coeff (Finsupp.equivFunOnFinite.symm fun i => (w i : ℕ))

theorem w978367 {P Q : MvPolynomial (Fin n) K} (p : P.IsHomogeneous d) (q : Q.IsHomogeneous d) (h : v233583 d P = v233583 d Q) :
    P = Q := by
  refine MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = d
  · have := congrFun h fun i => ⟨α i, Nat.lt_succ_of_le (e ▸ Finsupp.le_degree i α)⟩
    simpa [v233583] using this
  · rw [p.coeff_eq_zero e, q.coeff_eq_zero e]

theorem w361913 (n d r G t : ℕ) (c : ℝ) (r1 : 1 ≤ r) (c0 : 0 ≤ c) (h : (t : ℝ) ≤ Real.exp (16 * r ^ 2 * ((2 * r) ^ G * c))) :
    ((t ^ (d + 1) ^ n : ℕ) : ℝ) ≤ Real.exp ((2 * r) ^ (G + (n + d) * (n + d) + 4) * c) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg t) h _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ c0
  have a : (d + 1) ^ n ≤ (2 * r) ^ ((n + d) * (n + d)) :=
    calc (d + 1) ^ n ≤ (2 ^ d) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self n
      _ = 2 ^ (d * n) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ ((n + d) * (n + d)) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have b : 16 * r ^ 2 ≤ (2 * r) ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right r1 (by norm_num))
  have e : (d + 1) ^ n * (16 * r ^ 2) * (2 * r) ^ G ≤ (2 * r) ^ (G + (n + d) * (n + d) + 4) := by
    rw [pow_add, pow_add, mul_assoc ((2 * r) ^ G), mul_comm ((2 * r) ^ G)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
  exact_mod_cast e

theorem v302180 {X Y : Type} [Inhabited X] (p : X → Prop) (k : X → Y) (B : Finset Y) (h : ∀ x, p x → k x ∈ B) :
    ∃ T : Finset X, T.card ≤ B.card ∧ ∀ x, p x → ∃ x₀ ∈ T, p x₀ ∧ k x₀ = k x := by
  classical
  refine ⟨B.image fun y => if e : ∃ x, p x ∧ k x = y then e.choose else default, Finset.card_image_le, fun x hx => ?_⟩
  have e : ∃ x', p x' ∧ k x' = k x := ⟨x, hx, rfl⟩
  exact ⟨e.choose, Finset.mem_image.2 ⟨k x, h x hx, dif_pos e⟩, e.choose_spec⟩

open NumberField IsDedekindDomain in
theorem v688444 {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : K)
    (h : ∀ v ∉ S, x ∈ (v.valuation K).valuationSubring) : x ∈ Set.range (algebraMap (S.integer K) K) :=
  ⟨⟨x, h⟩, rfl⟩

open NumberField IsDedekindDomain in
theorem v075329 {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K))
    (h : v ∉ S) : ∃ f : S.integer K →+* (v.valuation K).valuationSubring,
      (v.valuation K).valuationSubring.subtype.comp f = algebraMap (S.integer K) K :=
  ⟨(algebraMap (S.integer K) K).codRestrict _ fun x => x.2 v h, rfl⟩

open NumberField IsDedekindDomain in
theorem v207317 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (1 : ℝ) ≤ 1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)| := by
  have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have b : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  linarith

end w341306.w618655.w486047
