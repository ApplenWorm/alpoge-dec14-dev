import P.M77963
import P.M93026
import P.M06671
import P.M69324
import P.M62955

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988
open w581521 w581521.w063846 K K.P Filter Matrix

theorem w132323 (D : w063846) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : w295602 D.n ℝ, ∀ i j, |D.w569409 y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := w581521.v783488.w309628.w814752 D.L
  set f := LinearMap.toContinuousLinearMap (w825663 D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : w295602 D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have w784294 : D.w569409 y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have w665339 : ∀ v, f v = w825663 D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [w665339, w063846.w569409, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : w295602 D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.w569409 y i j = (D.w569409 y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.w569409 y i j| = ‖(D.w569409 y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.w569409 y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [w784294, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have w087246 : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have w105579 : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left w105579 (norm_nonneg f)).trans (le_of_eq (by ring))

theorem w972370 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem w479313 {F : ℕ → ℕ} (g : w265480 F) : w226213 (w733626 F) := by
  intro D R b h l
  have := w126738.w975141 v783589.w175094 h.1
  have : w387423 (w975141 h.1) D 0 := ⟨h⟩
  have B : w524132 (A 200 R) := (w975141 h.1).w774495 200
  have w053395 : A 1 (A 200 R) ≤ b := (w972370 200).trans_le ((w283641 g R (j := 201) (i := 0) (k := 99)).trans (w298627 g l))
  have d : w580425 (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.w569409 y *ᵥ x)) ∧
      (∀ i j, |D.w569409 y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.v298013 D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : w295602 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ v337716 x‖ := w402775 (w975141 h.1) 200
  obtain ⟨K1, -, h1⟩ := w581521.w399875.w497977.low D
  obtain ⟨K2, -, h2⟩ := w132323 D
  obtain ⟨w513889, -, h3⟩ := w581521.w399875.w497977.w536605 D
  obtain ⟨w186441, -, h5⟩ := w581521.Z.w384949.w596354 (D := D)
  refine w765904 B d ?_ w053395
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop w513889, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop w186441] with u u1 w780697 w991243 u4 w801816
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (w581521.w399875.w497977.w374192 hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right w991243 (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right w801816 (norm_nonneg _))

end w399838.w276988
