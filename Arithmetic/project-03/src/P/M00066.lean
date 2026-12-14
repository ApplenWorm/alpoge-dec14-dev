module
public import P.M20980

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial
open scoped Polynomial.Bivariate

namespace w698571

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {u v w : K}
include hG

private theorem w810772 {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, w698571 F J x y (G^[i] b) (a j)) (w573381 : w698571 F J x y (G^[i] b) v) :
    w698571 F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.w877084 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine w698571.v078602 hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact w698571.mul hG (i := i + 1) (w698571.up hG (ha j) (Nat.le_succ i))
    (w698571.pow hG w573381 (hj'.trans hd))

theorem aeval {p : F[X]} (h : w698571 F J x y (G^[i] b) w) (hp : (w438057 F J).v185148.size p ≤ G^[i] b) :
    w698571 F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine w698571.up hG (w810772 hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((w438057 F J).v951357 hG hp) (Nat.le_succ i)
  · exact fun j => const ((w438057 F J).w940624 hG hp j)
  · exact w698571.up hG h (Nat.le_succ i)

theorem v390548 {P : F[X][Y]} (hu : w698571 F J x y (G^[i] b) u)
    (w573381 : w698571 F J x y (G^[i] b) v) (hP : (w438057 F J).w284285.size P ≤ G^[i] b) :
    w698571 F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine w698571.up hG (w810772 hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((w438057 F J).v185148.v951357 hG hP) (by omega)
  · exact fun j => w698571.aeval hG (i := i + 1) (w698571.up hG hu (Nat.le_succ i))
      ((w438057 F J).v185148.w940624 hG hP j)
  · exact w698571.up hG w573381 (by omega)

theorem trans (h : w698571 F J u v (G^[i] b) w) (hu : w698571 F J x y (G^[i] b) u)
    (w573381 : w698571 F J x y (G^[i] b) v) : w698571 F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, w307765, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ w307765]
  rw [hw]
  exact w698571.v964276 hG (i := i + 10) (w698571.v390548 hG hu w573381 hP)
    (w698571.v390548 hG hu w573381 hQ)

theorem w387302 {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, w698571 F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (w438057 F J).w284285.size (P a) ≤ G^[i + 2] b) ∧
      (w438057 F J).w284285.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold w698571 at hf
  choose P Q hP hQ w307765 e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have w439582 : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (w438057 F J).w284285.v904578 hG (hG.up (hP a) (Nat.le_succ i))
      ((w438057 F J).w284285.v094816 hG (w439582 a) fun c _ => hQ c)
  · exact hG.up ((w438057 F J).w284285.v094816 hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => w307765 c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end w698571

end w439130.w250134
