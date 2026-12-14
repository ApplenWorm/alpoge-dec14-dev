import P.M17244

namespace w595962

open MvPolynomial

variable {D ι : Type} {H : Set D} {x : D → ι → ℂ} {f : D → ℂ}

private noncomputable def w129126 (H : Set D) (x : D → ι → ℂ) : MvPolynomial ι ℚ →ₐ[ℚ] (H → ℂ) :=
  aeval fun i d => x d i

private theorem w685070 (d : H) :
    (Pi.evalRingHom (fun _ : H => ℂ) d).comp (w129126 H x).toRingHom = (aeval (x d)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_ <;> simp [w129126]

private theorem w214539 :
    w135217 H x f ↔ (w129126 H x).toRingHom.IsIntegralElem fun d : H => f d := by
  have key (q : Polynomial (MvPolynomial ι ℚ)) (d : H) : q.eval₂ (w129126 H x).toRingHom (fun d : H => f d) d =
      q.eval₂ (aeval (x d)).toRingHom (f d) := by
    rw [← w685070]
    exact Polynomial.hom_eval₂ q (w129126 H x).toRingHom (Pi.evalRingHom (fun _ : H => ℂ) d) fun d : H => f d
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, funext fun d => ?_⟩
    rw [key q d, h d.1 d.2, Pi.zero_apply]
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, fun d hd => ?_⟩
    have e := key q ⟨d, hd⟩
    rw [h] at e
    exact e.symm

theorem w135217.w186470 {n e : ℕ} (hn : n ≠ 0) (he : e ≠ 0) (h : w135217 H x fun d => n * f d ^ e) :
    w135217 H x f := by
  rw [w214539] at h ⊢
  let := (w129126 H x).toRingHom.toAlgebra
  have h' : IsIntegral (MvPolynomial ι ℚ) fun d : H => (n : ℂ) * f d ^ e := h
  have hc : IsIntegral (MvPolynomial ι ℚ) (w129126 H x (C (n : ℚ)⁻¹)) := isIntegral_algebraMap
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero he) ?_
  convert hc.mul h' using 1
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  funext d
  simp [w129126, this]

theorem w135217.transfer {D' ι' : Type} {H' : Set D'} {x' : D' → ι' → ℂ} {f' : D' → ℂ} (h : w135217 H x f)
    (P : ι → MvPolynomial ι' ℚ) (k : ∀ d' ∈ H', ∃ d ∈ H, f d = f' d' ∧ ∀ i, x d i = aeval (x' d') (P i)) :
    w135217 H' x' f' := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q.map (aeval P : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι' ℚ).toRingHom, hq.map _, fun d' hd' => ?_⟩
  obtain ⟨d, hd, hf, hx⟩ := k d' hd'
  rw [Polynomial.eval₂_map, ← hf, ← h d hd]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_ <;> simp [hx]

private theorem w683767 [Fintype ι] {m : Option ι →₀ ℕ} {n : ℕ} (hm : m.degree = n)
    (w713276 : m ≠ Finsupp.single none n) : m none < n := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option] at hm
  by_contra hlt
  have h0 : ∑ i, m (some i) = 0 := by omega
  refine w713276 (Finsupp.ext fun o => ?_)
  cases o with
  | none => simp only [Finsupp.single_eq_same]; omega
  | some i => simpa using Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i)

theorem w135217.w545209 [Fintype ι] {G : MvPolynomial (Option ι) ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (hn : G.coeff (Finsupp.single none n) ≠ 0) (alg : ∀ m, IsAlgebraic ℚ (G.coeff m))
    (h : ∀ d ∈ H, eval (fun o => o.elim (f d) (x d)) G = 0) : w135217 H x f := by
  classical
  rw [w214539]
  let := (w129126 H x).toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial ι ℚ) (H → ℂ) :=
    IsScalarTower.of_algebraMap_eq fun r => ((w129126 H x).commutes r).symm
  set s := Finsupp.single (none : Option ι) n with hs
  have int (m : Option ι →₀ ℕ) : IsIntegral (MvPolynomial ι ℚ)
      fun d : H => (G.coeff s)⁻¹ * G.coeff m * ∏ i, x d i ^ m (some i) := by
    have h1 : IsIntegral ℚ ((G.coeff s)⁻¹ * G.coeff m) := ((alg s).inv.mul (alg m)).isIntegral
    have h2 : IsIntegral (MvPolynomial ι ℚ) (Pi.constAlgHom ℚ H ℂ ((G.coeff s)⁻¹ * G.coeff m)) :=
      (h1.map _).tower_top
    have h3 : IsIntegral (MvPolynomial ι ℚ) (w129126 H x (∏ i, X i ^ m (some i))) := isIntegral_algebraMap
    convert h2.mul h3 using 1
    funext d
    simp [w129126]
  let a (m : Option ι →₀ ℕ) : integralClosure (MvPolynomial ι ℚ) (H → ℂ) := ⟨_, int m⟩
  refine isIntegral_trans (A := integralClosure (MvPolynomial ι ℚ) (H → ℂ)) _
    ⟨Polynomial.X ^ n + ∑ m ∈ G.support.erase s, Polynomial.monomial (m none) (a m),
      Polynomial.monic_X_pow_add ?_, funext fun d => ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun m hm => ?_)
    rw [Finset.mem_erase, mem_support_iff] at hm
    refine (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 (w683767 ?_ hm.1))
    rw [Finsupp.degree_eq_weight_one]
    exact hG hm.2
  · have e := h d d.2
    rw [eval_eq', ← Finset.add_sum_erase _ _ (mem_support_iff.2 hn)] at e
    have e' := congrArg ((G.coeff s)⁻¹ * ·) e
    simp only [Fintype.prod_option, Option.elim, mul_add, Finset.mul_sum, mul_zero, inv_mul_cancel_left₀ hn] at e'
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
      Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply]
    rw [← e']
    congr 1
    · simp [hs]
    · refine Finset.sum_congr rfl fun m _ => ?_
      change (G.coeff s)⁻¹ * G.coeff m * (∏ i, x d i ^ m (some i)) * _ = _
      ring

end w595962
