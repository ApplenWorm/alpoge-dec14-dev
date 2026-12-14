import P.M68241

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
open w581521.H
variable {D : w063846}

theorem w030235 {c : D.w498032} (h : v897839 c) {ε : ℝ} (ε0 : 0 < ε) : ∃ (α : w427199 D.n ℚ) (B : ℝ), D.v463352 D α ∧
    ∀ y ∈ c.set, ‖v481252 D α y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨π, p1, -, w042049, w182631⟩ := h
  obtain ⟨B, hB⟩ := c.w236842
  obtain ⟨s, s0, s1⟩ := exists_rat_btwn (lt_min ε0 one_pos)
  have s2 : 0 < s := by exact_mod_cast s0
  have iso := w182631 s⁻¹ (inv_pos.2 s2)
  have k : (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) * π 4 = (s * s) • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, w042049, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, w042049, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.inv_zpow', neg_neg, _root_.zpow_two]
  generalize (∑ a : Fin 5, s⁻¹ ^ (2 - (a.val : ℤ)) • π a) = α at iso k
  have w456038 : ∀ j, w343542 α *ᵥ (fun i => (c.N j i : ℝ)) = (s * s : ℝ) • fun i => (c.N j i : ℝ) := fun j => by
    have e : (fun i => (c.N j i : ℝ)) = w729349 (w684624 (c.N j)) := funext fun i => (Rat.cast_intCast _).symm
    have e2 : α *ᵥ w684624 (c.N j) = (s * s) • w684624 (c.N j) := by
      rw [← p1 j, mulVec_mulVec, k, smul_mulVec]
    rw [e, w506176, e2]
    exact funext fun i => by simp [w729349]
  obtain ⟨T, hT⟩ : ∃ T : w295602 D.n ℝ →L[ℝ] w295602 D.n ℝ, ∀ v, T v = w343542 α *ᵥ v := ⟨LinearMap.toContinuousLinearMap (w343542 α).mulVecLin, fun _ => rfl⟩
  refine ⟨α, ‖T‖ * B + ε * B, iso, fun y ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have b := hB t t0 x hx y ht
  have w475049 : T (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = (s * s : ℝ) • ∑ j, (t j / 2) • fun i => (c.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hT, w456038, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (c.N j i : ℝ)) = S at b w475049
  have e1 : v481252 D α y = T (y + S) - (s * s : ℝ) • S := by rw [map_add, w475049, add_sub_cancel_right, hT]; rfl
  have e2 : ‖S‖ ≤ B + ‖y‖ := by
    have := norm_sub_le (y + S) y
    rw [add_sub_cancel_left] at this
    linarith
  have w694113 : (s * s : ℝ) ≤ ε := (mul_le_of_le_one_left s0.le (lt_min_iff.1 s1).2.le).trans (lt_min_iff.1 s1).1.le
  have w033666 := mul_le_mul w694113 e2 (norm_nonneg _) ε0.le
  have w574061 := norm_sub_le (T (y + S)) ((s * s : ℝ) • S)
  rw [norm_smul, Real.norm_of_nonneg (mul_self_nonneg _)] at w574061
  rw [e1]
  linarith [T.le_opNorm_of_le b]
theorem w555126 (γ : w473129 D.n) : w343542 (w430843 γ) = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w442933 (α : w427199 D.n ℚ) (γ : w473129 D.n) (y : w295602 D.n ℝ) : v481252 D (α * w430843 γ) y = v481252 D α (v089970 γ y) := by
  show w343542 (α * w430843 γ) *ᵥ y = w343542 α *ᵥ w656176 ℝ γ *ᵥ y
  rw [w932100, w555126, mulVec_mulVec]
theorem w834391 {q : ℕ} {α : w427199 D.n ℚ} (h : w802580 D q α) {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ) : w802580 D q (α * w430843 γ) := by
  refine ⟨⟨(rank_mul_eq_left_of_isUnit_det _ α (isUnit_det_of_right_inverse (w619373 (R := ℚ) γ).1)).trans h.1.1, rfl,
    w954675.mul h.1.2.2.1 (w787498 g), fun y hy => ?_⟩, fun i j => ?_⟩
  · show v481252 D (α * w430843 γ) y ∈ D.X
    rw [w442933]
    exact h.1.2.2.2 _ (v783488.w851393.w893910 g hy)
  rw [mul_apply]
  refine Finset.sum_induction _ (fun x : ℚ => x.den ∣ q) (fun a b ha hb => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb))
    (one_dvd q) fun k _ => (Rat.mul_den_dvd _ _).trans ?_
  rw [show (w430843 γ k j).den = 1 from Rat.den_intCast _, mul_one]
  exact h.2 i k

end w581521.Z.w384949
