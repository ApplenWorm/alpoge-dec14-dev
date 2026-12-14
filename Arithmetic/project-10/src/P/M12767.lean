module
public import P.M95141

@[expose] public section

namespace w387988

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma w415685
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma w679260
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := w415685 H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  show (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma w798698 (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma w418763 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ w019674 (W.map (Int.castRingHom ℂ)) := by
  unfold w019674
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have w911673 : W.c₆ ≠ 0 := by
      intro w911673
      apply hΔ
      have := W.c_relation
      rw [h4, w911673] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs w911673
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma w846664 (A B : ℤ) : 0 < w444119 A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma w280087 {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (w573381 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply w573381
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem w198442 : w372742 := by
  intro w742125 w361493 w634877 w846492 k
  obtain ⟨c₀, hc₀, hSM⟩ := w742125
  obtain ⟨c₁, hc₁, hL⟩ := w634877
  refine ⟨(3 / 4) ^ (k * (k - 1) / 2) * (c₁ * c₀) ^ k, by positivity, ?_⟩
  intro W hΔ w159613 P hP
  obtain ⟨A, B, e, hdisc, w418967, hsize, w774704⟩ := hSM W hΔ w159613
  have hH : ∀ x y, w633609 (e (x + y)) + w633609 (e (x - y)) =
      2 * w633609 (e x) + 2 * w633609 (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact w361493 A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := w679260 (fun x => w633609 (e x)) hH
  let w139207 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : v292456 (W.baseChange ℚ) P = w139207.det := by
    unfold v292456
    congr 1
    ext i j
    simp only [Matrix.of_apply, w139207, hF, w774704]
  have hsymm : w139207.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, w139207, hF, add_comm (P j) (P i)]
    ring
  set μ := c₁ * w444119 A B with w795119
  have hμ : 0 < μ := mul_pos hc₁ (w846664 A B)
  have w800715 : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, w139207 i j * v i * v j := by
    intro v w573381
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact w280087 hP w573381
    have h1 := hL A B hdisc w418967 _ hnt
    rw [← hdiag, w798698] at h1
    exact h1
  obtain ⟨U, hU⟩ := w846492 k w139207 μ hsymm hμ w800715
  have w908846 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have w728137 : μ ^ k ≤ ∏ l, ∑ i, ∑ j, w139207 i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => w800715 _ (w908846 l))
    simpa using this
  have w463900 : 0 ≤ c₀ * log (w019674 (W.map (Int.castRingHom ℂ))) :=
    mul_nonneg hc₀.le (Real.log_nonneg (w418763 W hΔ))
  have w462571 : (c₁ * c₀) ^ k * log (w019674 (W.map (Int.castRingHom ℂ))) ^ k ≤ μ ^ k := by
    rw [← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg hc₁.le w463900) (mul_le_mul_of_nonneg_left hsize hc₁.le) k
  have hN : ((3 : ℝ) / 4) ^ (k * (k - 1) / 2) * (4 / 3) ^ (k * (k - 1) / 2) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hreg]
  calc (3 / 4) ^ (k * (k - 1) / 2) * (c₁ * c₀) ^ k *
        log (w019674 (W.map (Int.castRingHom ℂ))) ^ k
      ≤ (3 / 4) ^ (k * (k - 1) / 2) * ((4 / 3) ^ (k * (k - 1) / 2) * w139207.det) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (w462571.trans (w728137.trans hU)) (by positivity)
    _ = w139207.det := by rw [← mul_assoc, hN, one_mul]

end w387988
