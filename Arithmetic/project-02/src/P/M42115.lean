module
public import P.M45519

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w760550 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem w126999 {R σ : Type} [CommRing R] (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = Polynomial.derivative (optionEquivLeft R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul, mul_comm]
    | some i =>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul,
        pderiv_X_of_ne (Option.some_ne_none i), mul_comm]
theorem w717535 {G : ℕ → ℕ} (hT : v483322 G) {K κ τ : Type} [Field K] [CharZero K]
    [Fintype κ] [Fintype τ] (y : τ → K) (hy : AlgebraicIndependent ℚ y) (M : ℕ)
    (hcard : Fintype.card κ + Fintype.card τ + 1 ≤ M) (Z : κ → K) (w512847 : ∀ j, w854558 M y (Z j)) (z : K)
    (hz : w854558 M y z) (halg : IsAlgebraic (gen Z) z) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), 1 ≤ R.natDegree ∧ R.natDegree ≤ G M ∧ (∀ k, v992012 (G M) (R.coeff k)) ∧
      R.eval₂ (aeval Z).toRingHom z = 0 ∧ aeval Z R.leadingCoeff ≠ 0 := by
  classical
  have w886360 : v074912.w016549 G := hT.1.2.2.2.1
  let E : w198150 := { K := K, τ := τ, y := y, indep := hy }
  have hc : E.w889322 M Z := ⟨show Fintype.card τ ≤ M by omega, by omega, w512847⟩
  have hw : E.w889322 M fun _ : Unit => z := ⟨show Fintype.card τ ≤ M by omega, by simp; omega, fun _ => hz⟩
  have w578199 : ¬ AlgebraicIndependent (gen Z) fun _ : Unit => z := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h halg
  obtain ⟨P, hPb, hP0, i, w513159⟩ := w886360 E M κ Unit Z (fun _ => z) hc hw w578199
  let f : κ ⊕ Unit → Option κ := Sum.elim some fun _ => none
  have hfi : Function.Injective f := by rintro (a | a) (b | b) h <;> simp_all [f]
  let φ : MvPolynomial κ ℤ →+* K := (aeval Z).toRingHom
  have w000881 : ∀ Q : MvPolynomial (κ ⊕ Unit) ℤ,
      aeval (Sum.elim Z fun _ => z) Q = (optionEquivLeft ℤ κ (rename f Q)).eval₂ φ z := by
    intro Q
    have w990265 : (fun o : Option κ => o.elim z Z) ∘ f = Sum.elim Z fun _ => z := by
      funext s
      cases s <;> rfl
    rw [← w760550, aeval_rename, w990265]
  set p := optionEquivLeft ℤ κ (rename f P) with hp
  have hpz : p.eval₂ φ z = 0 := (w000881 P).symm.trans hP0
  have w441784 : (Polynomial.derivative p).eval₂ φ z ≠ 0 := by
    rw [hp, ← w126999, show (none : Option κ) = f (.inr i) from rfl, pderiv_rename hfi, ← w000881]
    exact w513159
  set q := p.map φ with hq
  have hqc : ∀ k, q.coeff k = φ (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have w190203 : q ≠ 0 := by
    intro h
    apply w441784
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hq, h]
    simp
  set d := q.natDegree with hd
  let R : Polynomial (MvPolynomial κ ℤ) :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
  have w797648 : ∀ k, R.coeff k = if k ≤ d then p.coeff k else 0 := by
    intro k
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  have w574969 : R.map φ = q := by
    ext k
    rw [Polynomial.coeff_map, w797648, hqc]
    split_ifs with hk
    · rfl
    · rw [map_zero, ← hqc]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hpd : φ (p.coeff d) ≠ 0 := by
    rw [← hqc]
    exact Polynomial.leadingCoeff_ne_zero.mpr w190203
  have w528665 : R.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [w797648]
      split_ifs
      · omega
      · rfl
    · simp only [w797648, le_refl, ↓reduceIte]
      exact fun h => hpd (by rw [h, map_zero])
  have w110546 : 1 ≤ d := by
    by_contra h
    have w075690 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hz' : q.eval z = 0 := by rw [hq, Polynomial.eval_map]; exact hpz
    rw [w075690, Polynomial.eval_C] at hz'
    exact w190203 (by rw [w075690, hz', map_zero])
  refine ⟨R, w528665 ▸ w110546, ?_, fun k => ?_, ?_, ?_⟩
  · rw [w528665]
    calc d ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = (rename f P).degreeOf none := natDegree_optionEquivLeft ℤ _
      _ ≤ (rename f P).totalDegree := degreeOf_le_totalDegree _ _
      _ ≤ G M := (hPb.rename f).1
  · rw [w797648]
    split_ifs
    · exact (hPb.rename f).w668931 k
    · exact w231464 _
  · rw [← Polynomial.eval_map, w574969, hq, Polynomial.eval_map]
    exact hpz
  · simp only [Polynomial.leadingCoeff, w528665, w797648, le_refl, ↓reduceIte]
    exact hpd

end w387988.w430892.w642734
