import Mathlib
import P.M28223
import P.M62824
import P.M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726

open Polynomial IntermediateField

noncomputable section

namespace w457279

theorem w985467 : w678746 := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem w663510 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ v818239 x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem w352275 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (w775528 : WeierstrassCurve.VariableChange F), w775528 • E = w651222 l := by
  have w999239 : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [w999239]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have w469865 : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, w441559⟩ := IsAlgClosed.exists_root _ (by rw [w469865]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at w441559
  obtain ⟨w694113, w166399⟩ : ∃ w694113 : F, w694113 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have w158765 : E.a₂ = -(e1 + e2 + w694113) - E.a₁ ^ 2 / 4 := by rw [w166399]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * w694113 + e2 * w694113) - E.a₁ * E.a₃ / 2 := by
    rw [w166399]; linear_combination w441559
  have w601993 : E.a₆ = -(e1 * e2 * w694113) - E.a₃ ^ 2 / 4 := by
    rw [w166399]; linear_combination he1 - e1 * w441559
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - w694113) * (e2 - w694113)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, w158765, ha4, w601993]
    ring
  have w647932 : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply w647932
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have w855628 : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst w855628
  refine ⟨(w694113 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, w651222]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, w651222, v150566, Units.val_inv_eq_inv_val,
      Units.val_mk0, w158765]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, w651222]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, w651222, Units.val_inv_eq_inv_val,
      Units.val_mk0, w158765, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, w651222, Units.val_inv_eq_inv_val,
      Units.val_mk0, w158765, ha4, w601993]
    field_simp
    ring

theorem w759478 (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ w139480 d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with w836095
  have w311473 : (d : ℝ) ≤ X := by rw [w836095]; nlinarith
  have hX : 1 ≤ X := le_trans hd' w311473
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | w128625
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have w111869 : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have w463900 : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have w815779 : 1 ≤ X * u := by nlinarith
  have w010422 : A ≤ 1011960000 * (X * u) := by
    have w747348 : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have w583709 : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left w747348 (by positivity)
    have w462446 : (d : ℝ) * u ≤ X * u := by nlinarith
    have w810668 : X ≤ X * u := by nlinarith
    have w623347 : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [w836095]; ring
    linarith
  have hell : ((w139480 d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((w139480 d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold w139480
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le w010422 (by positivity)
    nlinarith
  have w271105 : (N : ℝ) ≤ ((w139480 d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [w111869]; exact le_trans w271105 (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := w111869.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem w370003 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, w825720 W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, w775528, h⟩ := w352275 (W.baseChange (AlgebraicClosure K))
  exact ⟨l, w775528, h⟩

end w457279

theorem w611827 : w678746 := w457279.w985467

theorem w007423 : v155653 := by
  intro hIE w482950 _ K _ _ W _ N w672386 w890153
  obtain ⟨l, w068746⟩ := w457279.w370003 W
  exact w457279.w759478 _ _ _ _ Module.finrank_pos (w457279.w663510 _)
    (w482950 K W l w068746) (hIE K W N l w068746 w672386 w890153)

end

end w733392.w556726
