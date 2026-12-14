import P.M03596
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace w403962.w820376.w552837.w205963
open MvPolynomial

section w147029
variable {τ : Type} [Fintype τ]

def w220306 (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem w828871 (P Q : MvPolynomial τ ℤ) :
    w220306 x v (P + Q) = w220306 x v P + w220306 x v Q := by
  simp [w220306, add_mul, Finset.sum_add_distrib]

theorem w356784 (P Q : MvPolynomial τ ℤ) :
    w220306 x v (P - Q) = w220306 x v P - w220306 x v Q := by
  simp [w220306, sub_mul, Finset.sum_sub_distrib]

theorem w042866 (z : ℤ) : w220306 x v (C z) = 0 := by simp [w220306]

theorem w651834 [DecidableEq τ] (u : τ) : w220306 x v (X u) = v u := by
  simp [w220306, pderiv_X, Pi.single_apply]

theorem w984290 (P Q : MvPolynomial τ ℤ) :
    w220306 x v (P * Q) = aeval x P * w220306 x v Q + aeval x Q * w220306 x v P := by
  simp only [w220306, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem w347570 (z : ℤ) (P : MvPolynomial τ ℤ) : w220306 x v (C z * P) =
    z * w220306 x v P := by
  rw [w984290, w042866]
  simp

theorem w000428 (P : MvPolynomial τ ℤ) (n : ℕ) :
    w220306 x v (P ^ n) = n * aeval x P ^ (n - 1) * w220306 x v P := by
  simp only [w220306, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem w556684 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    w220306 x v (∑ i ∈ t, f i) = ∑ i ∈ t, w220306 x v (f i) := by
  simp only [w220306, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem w833977 [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    w220306 x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [w220306]

omit [Fintype τ] in
theorem w617387 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem w164211 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem w781064 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    w220306 x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * w220306 x v
        (φ l) := by
  simp only [w220306, w617387, map_sum, map_mul, w164211, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end w147029

def w475112 {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem w212706 {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (w475112 q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [w475112, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have w728137 : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [w728137, hc, map_mul, map_pow]
  ring

theorem w115136 {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (w475112 q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (w220306 a t) (w212706 q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, w220306 a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, w347570, w651834]
  have w986238 : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [w781064] at h
  simp only [e, w986238] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, w347570, aeval_X_left_apply] at h
  simpa [w220306] using h

theorem w052090 {σ : Type} (z : ℤ) : w403962.w526300 (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, w403962.w289370]

theorem w103574 {σ : Type} (u : σ) : w403962.w526300 (X u : MvPolynomial σ ℤ) = 1 :=
  (w403962.w289370 (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem w218220 {σ : Type} (z : ℤ) (u : σ) : w403962.w526300 (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, w403962.w289370]

theorem w475841 {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem w294053 {σ : Type} (P Q : MvPolynomial σ ℤ) : w403962.w526300 (P - Q) ≤
    w403962.w526300 P + w403962.w526300 Q := by
  rw [sub_eq_add_neg]
  exact (w403962.w187810 _ _).trans (by rw [w403962.w423254])

theorem w897109 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, w403962.w526300 (f i) ≤ B) : w403962.w526300 (∑ i ∈ t, f i) ≤ t.card * B :=
  (w403962.w856059 _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem w840866 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem w945582 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    w403962.w526300 (rename f P) = w403962.w526300 P := by
  classical
  unfold w403962.w526300
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end w403962.w820376.w552837.w205963
