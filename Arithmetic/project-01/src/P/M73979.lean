module
public import P.M40232

noncomputable section
namespace w439130.w611278.w960669.w607030
open MvPolynomial Finset

variable {σ R S S' : Type} [CommRing R] [CommRing S] [CommRing S']

private theorem w819596 [Algebra R S] [Algebra R S'] (j : S →ₐ[R] S') (c : S') (x : σ → S) {w : σ → ℕ} {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsWeightedHomogeneous w n) :
    aeval (fun i => c ^ w i * j (x i)) P = c ^ n * j (aeval x P) := by
  rw [aeval_def, eval₂_eq, aeval_def, eval₂_eq, map_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [← hP (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, ← prod_pow_eq_pow_sum, map_mul, AlgHom.commutes,
    map_prod, mul_left_comm, ← prod_mul_distrib]
  simp only [mul_pow, ← pow_mul, map_pow, smul_eq_mul, mul_comm (d _)]

private theorem w519065 (j : S →+* S') (c : S') (t : σ → S) (y : S) {wt m : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : ∀ i, q.coeff i = 0 ∨ ∃ d, d + i * wt = m ∧ (q.coeff i).IsHomogeneous d) :
    q.eval₂ (aeval fun i => c ^ 1 * j (t i)).toRingHom (c ^ wt * j y) = c ^ m * j (q.eval₂ (aeval t).toRingHom y) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain h | ⟨d, rfl, h⟩ := hq i
  · simp [h]
  · refine (congrArg (· * _) (w819596 j.toIntAlgHom c t h)).trans ?_
    simp only [map_mul, map_pow, RingHom.toIntAlgHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

private theorem w400423 [Algebra R S] (x : σ → S) (w : σ → ℕ) (n : ℕ) (P : MvPolynomial σ R) :
    (aeval (fun i => Polynomial.X ^ w i * Polynomial.CAlgHom (R := R) (x i)) P).coeff n =
      aeval x (weightedHomogeneousComponent w n P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial d r =>
    have h := isWeightedHomogeneous_monomial w d r rfl
    rw [w819596 _ _ _ h, weightedHomogeneousComponent_of_mem h, Polynomial.CAlgHom_apply, mul_comm,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp

private theorem v066753 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : ∃ (S' : Type) (_ : CommRing S')
    (_ : Algebra R S') (j : Polynomial S →ₐ[R] S') (c : S'ˣ), Function.Injective j ∧ j Polynomial.X = c :=
  ⟨Localization.Away (Polynomial.X : Polynomial S), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _,
    (IsLocalization.Away.algebraMap_isUnit Polynomial.X).unit,
    IsLocalization.injective _ (Submonoid.powers_le.2 Polynomial.monic_X.mem_nonZeroDivisors), rfl⟩

public theorem w961378 : w250646 := by
  intro ι α β γ K _ _ _ _ s ρ n w θ u v π p _ _ G e P hG hP
  refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ P, fun S _ _ t y D hD hF => ?_⟩
  obtain ⟨S', _, _, j, c, inj, hc⟩ := v066753 (w357961.w080701.w702044 p) S
  let i := j.comp Polynomial.CAlgHom
  obtain ⟨h₁, h₂, h₃⟩ := π.homogeneous
  have F₀ := w519065 i.toRingHom c t y (q := π.F) (wt := π.wt) (m := π.F.natDegree * π.wt) fun l =>
    (lt_or_ge π.F.natDegree l).imp Polynomial.coeff_eq_zero_of_natDegree_lt fun h =>
      ⟨_, by rw [← add_mul, Nat.sub_add_cancel h], h₂ l h⟩
  have F₁ := w519065 i.toRingHom c t y (q := π.F.derivative) (wt := π.wt) (m := (π.F.natDegree - 1) * π.wt)
    fun l => (lt_or_ge π.F.natDegree (l + 1)).imp
      (fun h => by rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]) fun h =>
        ⟨(π.F.natDegree - (l + 1)) * π.wt, by rw [← add_mul]; congr 1; omega, by
          rw [Polynomial.coeff_derivative, mul_comm]
          simpa using (h₂ _ h).C_mul (l + 1 : ℤ)⟩
  have key := hP S' _ _ (c ^ π.Δ.totalDegree * Units.map (i : S →* S') D)
    ((w819596 i.toRingHom.toIntAlgHom c t h₁).trans (by simp [hD])) (by rw [hF, map_zero, mul_zero] at F₀; exact F₀)
  have x : (fun o => (c ^ π.Δ.totalDegree * Units.map (i : S →* S') D)⁻¹.1 * (π.num o).eval₂
      (aeval fun l => c.1 ^ 1 * i.toRingHom (t l)).toRingHom (c.1 ^ π.wt * i.toRingHom y)) =
      fun o => c.1 ^ (o.elim 1 fun _ => 0) * i (D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) := funext fun o => by
    rw [w519065 _ _ _ _ (h₃ o), Units.inv_mul_eq_iff_eq_mul, Units.val_mul, Units.coe_map, mul_mul_mul_comm,
      MonoidHom.coe_coe, ← map_mul, Units.mul_inv_cancel_left, pow_add, Units.val_pow_eq_pow_val]
    rfl
  replace key := key.trans (congrArg₂ (· * ·) F₁ ((congrArg (aeval · G) x).trans (w819596 i c _ hG)))
  rw [← w400423, @inj (aeval _ P) (Polynomial.C (π.F.derivative.eval₂ (aeval t).toRingHom y *
    aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G) *
      Polynomial.X ^ (e + (π.F.natDegree - 1) * π.wt)), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  rw [comp_aeval_apply, map_mul, map_mul, map_mul, map_pow, hc]
  refine (congrArg (aeval · P) (funext fun o => ?_)).trans (key.trans ?_)
  · rw [map_mul, map_pow, hc]
    cases o <;> rfl
  · simp only [i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, Polynomial.CAlgHom_apply]
    ring

end w439130.w611278.w960669.w607030
