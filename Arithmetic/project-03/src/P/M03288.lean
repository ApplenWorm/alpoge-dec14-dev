import P.M71594
import P.M86725

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def w557835 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem w895462 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, w860235 h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem w977717 (h : w421579 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ w744849 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := w842939 h i
  have e : w744849 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [w148294]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, w860235 h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem w648137 (h : w421579 W) (i : ν) (z : ν → ℂ) : v384309 W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := w054802 h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (w305819.mul_left _) fun l => w803615 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [v384309, ← (w557835 i).tsum_eq]
  refine ((w557835 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((w557835 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [w557835, m.2]
    · simp [w557835, hj]
  simp only [Function.comp_apply, e]
  rw [w895462 h.1, w340837, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem w986416 (h : w421579 W) (i : ν) (z : ν → ℂ) : v384309 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * v384309 (w452761 i W) (w744849 i W *ᵥ z) := by
  have h0 := w842939 h i
  rw [w648137 h i, w648137 (w711506 h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : w452761 i W *ᵥ x = w744849 i W *ᵥ W *ᵥ x := by
    have e := w150400 W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, w148294]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : w452761 i W i i = -1 / W i i := by simp [w452761]
  have w694113 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have w033666 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ w744849 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [w977717 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, w694113, ← mulVec_smul, ← mulVec_add, w148294, w148294,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have w574061 := congrArg ex w033666
  rw [w340837, w340837] at w574061
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * w574061

theorem w432085 (h : w421579 W) (i : ν) :
    (w703122 i).w643928 W (w452761 i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := w842939 h i
  refine ⟨one_div_ne_zero ?_, ⟨w744849 i W, ?_, w755018 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [w728943, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : v422919 2 (w703122 i).w755921 = 0 := by
      rw [show (w703122 i).w755921 = 0 from rfl]
      ext j <;> simp [v422919, w502884]
    have e1 : w040329 ((w703122 i).map a).1 = w040329 a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((w703122 i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [w040329]
      · simp [w040329, hj]
    have e2 : w040329 a.1 ⬝ᵥ w443008 W a + -(w443008 W a i ^ 2 / W i i) =
        w040329 ((w703122 i).map a).1 ⬝ᵥ w744849 i W *ᵥ w443008 W a := by
      have w694113 : w443008 W a i = (W *ᵥ w040329 a.1) i + a.2 i := rfl
      rw [w977717 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, w694113, w040329, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, v159054, add_zero, w385834, w385834, w755018 h, w986416 h i, ← e2, w340837]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, w340790]
    ring

end w595962
