module
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w443164
open MvPolynomial
open w439130.V.w214750.v126221 (subst)

variable {K : Type} [Field K] [CharZero K]

variable {K : Type} [Field K] [CharZero K]

private def v996365 (D : Derivation ℚ K K) : Subring K where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := D.map_zero
  neg_mem' {a} ha := by
    change D a = 0 at ha
    change D (-a) = 0
    rw [map_neg, ha, neg_zero]

private theorem w542055 {D : Derivation ℚ K K} {x : K} : x ∈ v996365 D ↔ D x = 0 := Iff.rfl

theorem w537206 {σ : Type} (D : Derivation ℚ K K) (P : MvPolynomial σ K) (t : σ → K)
    (hP : ∀ α, D (P.coeff α) = 0) (ht : ∀ i, D (t i) = 0) : D (MvPolynomial.eval t P) = 0 :=
  w542055.1 (MvPolynomial.eval_mem (s := v996365 D) (fun α _ => hP α) ht)

private theorem w865450 (D : Derivation ℚ K K) (p : Polynomial K) (hc : ∀ n, D (p.coeff n) = 0)
    (x : K) : D (p.eval x) = (Polynomial.derivative p).eval x * D x := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def, Polynomial.sum_def, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hc n, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

theorem w286375 (D : Derivation ℚ K K) {p : Polynomial K} (hp : p ≠ 0)
    (hc : ∀ n, D (p.coeff n) = 0) {x : K} (hx : p.eval x = 0) : D x = 0 := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_contra w252782
    have hd : p.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at hx
      exact hp (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ by rw [hx, Polynomial.C_0])
    have hdx : (Polynomial.derivative p).eval x = 0 := by
      have := w865450 D p hc x
      rw [hx, D.map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right w252782
    have w713276 : Polynomial.derivative p ≠ 0 := fun h0 =>
      hd (Polynomial.derivative_eq_zero.1 h0)
    have hc' : ∀ n, D ((Polynomial.derivative p).coeff n) = 0 := fun n => by
      have : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; ring
      rw [Polynomial.coeff_derivative, Derivation.leibniz, hc, smul_zero, add_zero, this, D.map_natCast, smul_zero]
    exact w252782 (ih _ (h ▸ Polynomial.natDegree_derivative_lt hd) w713276 hc' hdx rfl)

omit [CharZero K] in
private theorem w891166 {γ ι : Type} (y : γ → K) (w : ι → K) (G : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial.eval w (subst y G) = MvPolynomial.aeval (Sum.elim y w) G := by
  have : (MvPolynomial.eval w).comp
      (aeval (Sum.elim (fun k => C (y k)) X) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι K).toRingHom
      = (aeval (Sum.elim y w) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by cases i <;> simp)
  exact RingHom.congr_fun this G

private theorem w196436 {γ ι : Type} (E : Derivation ℚ K K) (y : γ → K) (hy : ∀ k, E (y k) = 0)
    (G : MvPolynomial (γ ⊕ ι) ℤ) (m : ι →₀ ℕ) : (subst y G).coeff m ∈ v996365 E := by
  classical
  induction G using MvPolynomial.induction_on generalizing m with
  | C a =>
    have : subst y (C a : MvPolynomial (γ ⊕ ι) ℤ) = C (a : K) := by simp [subst]
    rw [this, coeff_C]
    split_ifs
    · exact intCast_mem _ a
    · exact zero_mem _
  | add p q hp hq =>
    have : subst y (p + q) = subst y p + subst y q := by simp [subst]
    rw [this, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hp m) (hq m)
  | mul_X p n hp =>
    cases n with
    | inl k =>
      have : subst y (p * X (Sum.inl k)) = subst y p * C (y k) := by simp [subst]
      rw [this, mul_comm, coeff_C_mul, mul_comm]
      exact mul_mem (hp m) (hy k)
    | inr i =>
      have : subst y (p * X (Sum.inr i)) = subst y p * X i := by simp [subst]
      rw [this, coeff_mul_X']
      split_ifs
      · exact hp _
      · exact zero_mem _

theorem w371021 (hC : w397723) {γ κ : Type} (y : γ → K) (t : κ → K)
    (v : κ → Derivation ℚ K K) (w573381 : ∀ i k, v i (t k) = 0 ↔ i ≠ k) (hvy : ∀ i k, v i (y k) = 0)
    (G : MvPolynomial (γ ⊕ Option κ) ℤ) (hG : subst y G ≠ 0) (ξ : K)
    (hξ : MvPolynomial.aeval (Sum.elim y fun o : Option κ => o.elim ξ t) G = 0) (D : Derivation ℚ K K)
    (w215061 : ∀ k, D (y k) = 0) (w378312 : ∀ i, D (t i) = 0) : D ξ = 0 := by
  set q := optionEquivLeft K κ (subst y G) with hq
  have hE : ∀ E : Derivation ℚ K K, (∀ k, E (y k) = 0) → ∀ n d, E ((q.coeff n).coeff d) = 0 := fun E hy n d => by
    rw [hq, optionEquivLeft_coeff_coeff]
    exact w196436 E y hy G _
  have w190203 : q ≠ 0 := fun h0 => hG ((optionEquivLeft K κ).injective (h0.trans (map_zero _).symm))
  set p := Polynomial.map (MvPolynomial.eval t) q with w218842
  have hp : p ≠ 0 := by
    intro h0
    have hlc : MvPolynomial.eval t q.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, ← w218842, h0, Polynomial.coeff_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 w190203
      (hC K κ t v q.leadingCoeff w573381 (fun i α => hE (v i) (hvy i) _ α) hlc)
  have hc : ∀ n, D (p.coeff n) = 0 := fun n => by
    rw [w218842, Polynomial.coeff_map]
    exact w537206 D _ t (fun α => hE D w215061 n α) w378312
  have hx : p.eval ξ = 0 := by
    rw [w218842, hq, ← optionEquivLeft_elim_eval, w891166]
    exact hξ
  exact w286375 D hp hc hx

end w439130.V.w121505.w443164
