module
public import P.M96274

@[expose] public section

noncomputable section

namespace w387988

open MvPolynomial w804548

def w107155 : w804548 ℚ 2 where
  form := ![X 0 ^ 2 + X 1 ^ 2, X 1 ^ 2]
  homogeneous := by
    intro e
    fin_cases e
    · exact (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
    · exact isHomogeneous_X_pow 1 2
  w863547 := by
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext e
    fin_cases e
    · simpa [h1] using h0
    · simpa using h1

variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d)

theorem w749381 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    (fun e => aeval x (f.w014778 i e)) = f.w237381^[i] x := by
  induction i with
  | zero => funext e; simp [w014778]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext e
    simp only [w014778, w237381, aeval_bind₁]

theorem w913783 (i : ℕ) {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    f.w237381^[i] x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (f.w863547 _ fun e => congrFun h e)

theorem w151026 (i : ℕ) (e : Fin 2) : (f.w014778 i e).IsHomogeneous (d ^ i) := by
  induction i generalizing e with
  | zero => simpa [w014778] using isHomogeneous_X F e
  | succ i ih =>
    have := (f.homogeneous e).aeval (f.w014778 i) ih
    simpa [w014778, pow_succ, aeval_eq_bind₁] using this

theorem w250685 {A : Type*} [CommRing A] [Algebra F A] (G : MvPolynomial (Fin 2) F) (a : A) :
    Polynomial.aeval a (w754557 G) = aeval ![a, 1] G := by
  have h : (fun e => Polynomial.aeval a ((![Polynomial.X, 1] : Fin 2 → Polynomial F) e)) =
      ![a, 1] := by
    ext e; fin_cases e <;> simp
  rw [w754557, ← AlgHom.comp_apply, comp_aeval, h]

theorem w761313 (G : MvPolynomial (Fin 2) F) (a : F) : (w754557 G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, w250685]
  rfl

theorem w310208 {K : Type*} [CommRing K] {G : MvPolynomial (Fin 2) K} {m : ℕ}
    (hG : G.IsHomogeneous m) (c : K) (x : Fin 2 → K) : eval (c • x) G = c ^ m * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s 0 + s 1 = m := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← hs', pow_add]
  ring

namespace w804548

theorem w347068 {x : Fin 2 → F} (hx : x ≠ 0) : f.apply x ≠ 0 := by
  intro h
  have h0 := f.w863547 (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [MvPolynomial.aeval_algebraMap_apply]
    simpa [apply] using congrArg (algebraMap F (AlgebraicClosure F)) (congrFun h e)
  exact hx (funext fun e => (algebraMap F (AlgebraicClosure F)).injective (by
    simpa using congrFun h0 e))

theorem w364578 {x : Fin 2 → F} (hx : x ≠ 0) (k : ℕ) : f.apply^[k] x ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.w347068 ih

theorem w736151 (c : F) (x : Fin 2 → F) (k : ℕ) :
    f.apply^[k] (c • x) = c ^ d ^ k • f.apply^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext e
    simp only [apply, Pi.smul_apply, smul_eq_mul, w310208 (f.homogeneous e),
      pow_succ, pow_mul]

end w804548

theorem w514345 (β : F) (i : ℕ) :
    IsCoprime (w754557 (f.w633258 β i)) (w754557 (f.w014778 i 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (K := AlgebraicClosure F) _ _ _).2 ?_
  intro a
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [w250685] at h0 h1
  have w713276 : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  apply w913783 f i w713276
  rw [← w749381]
  funext e
  fin_cases e
  · simpa [w633258, h1] using h0
  · simpa using h1

end w387988
