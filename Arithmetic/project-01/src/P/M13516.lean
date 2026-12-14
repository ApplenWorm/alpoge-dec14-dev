import P.M98206
import P.M05632
import P.M58490
import P.M02552
import P.M62452
import P.M57335
import P.M06798

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w983323 {m : ℕ} (b : w529675 (Fin g) m) : m • w837989 b ∈ w829584 (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine w448538.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [w446404, w837989] <;> field_simp

theorem w016434 {m k : ℕ} (d : m ∣ k) {a : w811617 (Fin g)} (h : m • a ∈ w829584 _) : k • a ∈ w829584 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem w046033 (s : w421579 Ω) (x : V (Fin g)) (l) : ‖w385834 Ω (x + w502884 l)‖ = ‖w385834 Ω x‖ := by
  rw [w006473 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, w490879, one_mul]

theorem w368908 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) : w313887 (w733006 r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.w937067 even_two two_ne_zero ((2 : ℝ)⁻¹ • v382633 (w837989 b)))
  have h1 : w385834 Ω (v382633 (w837989 b + w837989 c)) ≠ 0 := by
    simp only [w242173.K.v821038, v159054, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [w905988, w072210 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := w340999 z (b := w837989 b + w837989 c) (by
    rw [smul_add]; exact add_mem (w983323 b) (w016434 d (w983323 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show w837989 i - w837989 b = w837989 c - w446404 l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (w016434 (by norm_num) (w983323 c)) (nsmul_mem (w448538.2 ⟨l, rfl⟩) _)
  · rw [e, w905988, w965258, ← norm_ne_zero_iff, w046033 s, norm_ne_zero_iff] at h1
    exact h1

theorem w437745 (z : r ≠ 0) (s : w421579 Ω) {a : w811617 (Fin g)} (h : r • a ∈ w829584 _) : ‖w385834 Ω (v382633 a)‖ ≤ ‖w733006 r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := w340999 z h
  rw [w905988, w965258, w046033 s]
  exact norm_le_pi_norm (w733006 r Ω) i

theorem w126115 (s : w421579 Ω) : ∃ x, 1 ≤ ‖w385834 Ω x‖ ∧ ∀ y, ‖w385834 Ω y‖ ≤ ‖w385834 Ω x‖ := by
  obtain ⟨K, w456038, w475049⟩ := w843989 (n := Fin g)
  obtain ⟨x, -, hx⟩ := w456038.exists_isMaxOn ((w475049 0).imp fun _ h => h.1)
    s.w499379.v887515.norm.continuousOn
  have all : ∀ y, ‖w385834 Ω y‖ ≤ ‖w385834 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := w475049 y
    rw [w046033 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := w047628.w971586 s 0
  have z : w047628.v722287 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [w047628.v722287]
  simp only [w047628.co, w047628.w279812, z, zero_dotProduct, mul_zero, add_zero, neg_zero, w340790,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := w047628.w778835 (0 : Fin g → ℝ)) (f := fun y => w385834 Ω (0, y)) (C := ‖w385834 Ω x‖)
    (by rw [w047628.w907786]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, w047628.w907786] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) : 1 ≤ 2 ^ g * ‖w733006 r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := w126115 s
  obtain ⟨c, hc⟩ := (w603196 s two_ne_zero).w833144
  have w314287 := norm_nonneg (w733006 r Ω)
  set N := ‖w733006 r Ω‖ with hN
  set S := ‖w385834 Ω x‖
  have key : ∀ a : w811617 (Fin g), 2 ^ g * ‖w385834 Ω (v382633 a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (w603196 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := w437745 z s (w016434 d (w983323 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, w490879, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (v382633 (a + a + w837989 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖w385834 Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.w499379.v887515.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (w216004 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one w314287 this (by norm_num)
  nlinarith

end w357067.K.w196953

end
