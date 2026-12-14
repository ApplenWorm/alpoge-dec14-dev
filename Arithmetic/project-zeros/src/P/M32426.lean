module

public import P.M91130
public import P.M68864
public import P.M20950

@[expose] public section

noncomputable section

namespace w920300.Base.w061106

open w883580 w414292

theorem w831346 {ce c : ℕ} {B x h : ℝ} {sc : w816080} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : w665743.w864537 ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w254762 : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.w487912
  have w112154 : sc.T ≤ h := (le_self_pow₀ w857782 hc).trans hS.w712866
  have w306346 : 1 ≤ h * sc.T := by nlinarith
  have w726002 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.w654244
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.w694196 P hP).1.trans (sc.w694196 P hP).2
  have w206306 : 1 ≤ sc.lo := (one_le_pow₀ w306346).trans hS.w406919
  have hx0 : 0 < x := by linarith
  refine ⟨w857782, w254762, w112154, w306346, Real.log_nonneg (by linarith), ?_, Real.log_le_log w404670 (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.w406919.trans w726002)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.w487912
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.w804391
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem w237551 {ce c c₀ : ℕ} {B x h η w131939 w328809 M a : ℝ} {sc : w816080} (hS : w665743.w864537 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (hx : 16 ≤ x) (w328808 : 1 ≤ Real.log x) (w186227 : 0 < w328809)
    (w999006 : w328809 ≤ M) (w574061 : M * Real.log x + 3 ≤ x) (w198273 : η⁻¹ ≤ x ^ |a|) (w281399 : 0 ≤ w131939)
    (w804400 : w131939 ≤ w328809 * Real.log x) (w904371 : c₀ ≤ c) (w674239 : (c₀ : ℝ) + w328809 + 1 ≤ c) (w524358 : |a| + 1 ≤ c) :
    w386538 c₀ sc (w539914 h η hh hη w018422 ⌈w131939 / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (w539914 h η hh hη w018422 ⌈w131939 / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((w539914 h η hh hη w018422 ⌈w131939 / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have w614570 := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at w674239
    linarith
  have hS0 := w920300.v468098.v426013.w924820 hx1 w904371 hS
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w254762 : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.w487912
  have w630621 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.w487912
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w482157 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have w804065 : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈w131939 / η⌉₊ with w794563
  set w202795 : ℕ := ⌈Real.log 2 / η⌉₊ with w407437
  have w933651 : (kl : ℝ) ≤ w131939 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg w281399 hη.le)).le
  have w779503 : (w202795 : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have w325636 : (kl : ℝ) * η ≤ w328809 * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right w933651 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have w908825 : (w202795 : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right w779503 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have w354342 : ∀ t : ℝ, t ≤ w328809 * Real.log x + 1 → Real.exp t ≤ x ^ (w328809 + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (w328809 * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ w328809 * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ w328809 * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (w328809 + 1) := (Real.rpow_add_one hx0.ne' w328809).symm
  have w013405 : x ^ (w328809 + 1) ≤ sc.T := (hrp (by linarith)).trans w630621
  have w829674 : x ^ (w328809 + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (w328809 + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub w904371]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le w254762 _)
  have w919454 : Real.exp (kl * η) ≤ x ^ (w328809 + 1) := w354342 _ (by linarith)
  have w054397 : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have w814361 : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have w874779 : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' w904371]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (w919454.trans w829674) (pow_nonneg w404670.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.w712866
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have w813904 : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos w814361 w404670).le (mul_le_mul_of_nonneg_right w054397 w404670.le) _
  have w040200 : (((kl + w202795 : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : w131939 / η ≤ w328809 * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul w804400 w198273 (inv_nonneg.2 hη.le) (mul_nonneg w186227.le w804065)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right w482157.le hi
      linarith
    have w682630 : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans w630621
    have w911673 : w328809 * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w999006 w804065) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right w574061 (by linarith)
    push_cast
    linarith
  have w491383 : Real.exp (((kl + w202795 : ℕ) : ℝ) * η) ≤ sc.T := (w354342 _ (by push_cast; linarith)).trans w013405
  have w665466 : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (w919454.trans w013405) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.w849148
  refine ⟨?_, w665466, w813904.trans hS0.w919198⟩
  unfold w386538
  exact ⟨w040200, w491383, w874779, w813904.trans hS0.w406919, w813904.trans hS0.w659948, hS0.w537392, hS0.thin, hS0.w272391⟩

theorem w265185 {A w328809 w153377 ℓ w047994 w260135 w413276 w565278 w744651 w805095 : ℝ} {k₁ u : ℕ} (hA : A = |w153377| + 2 * w328809 + 4) (w186227 : 0 < w328809)
    (w122429 : 0 ≤ ℓ) (w719602 : (A + 5) * Real.log 2 ≤ ℓ) (w578897 : A ≤ k₁) (w053627 : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : w047994 ≤ Real.exp ((1 + w328809) * ℓ)) (hP2 : w260135 ≤ Real.exp ((2 + 2 * w328809) * ℓ))
    (w146387 : w413276 ≤ Real.exp (ℓ / 8)) (w376242 : w565278 ≤ Real.exp (ℓ / 8)) (w404670 : w744651 ≤ Real.exp (ℓ / 8))
    (w957931 : w805095 ≤ Real.exp (ℓ / 8)) (w712379 : 0 ≤ w260135) (w586426 : 0 ≤ w413276) (w815241 : 0 ≤ w565278) (w930678 : 0 ≤ w744651) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      w260135 * w565278 * w744651 ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      w047994 * w744651 ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * w805095 ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * w805095 ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * w413276 * w565278 * w744651 ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w932763 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have w462571 : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact w538386 j
  have w671926 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg w153377]
  have w976842 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul w578897 hu1 w122429 (Nat.cast_nonneg _)
  have w182861 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 w932763 (by linarith)
    nlinarith
  have w271105 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [w462571]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [w462571, w462571, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨w182861, w271105, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w271105]
    have h1 : (2 + 2 * w328809) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg w153377]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 w122429 (by linarith)
    calc w260135 * w565278 * w744651 ≤ Real.exp ((2 + 2 * w328809) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 w376242 w815241 (Real.exp_pos _).le) w404670 w930678 (by positivity)
      _ = Real.exp ((2 + 2 * w328809) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [w462571]
    have h1 : (1 + w328809) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg w153377]
    calc w047994 * w744651 ≤ Real.exp ((1 + w328809) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 w404670 w930678 (Real.exp_pos _).le
      _ = Real.exp ((1 + w328809) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left w957931 (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left w957931 (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : w413276 * w565278 * w744651 ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul w146387 w376242 w815241 (Real.exp_pos _).le) w404670 w930678 (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * w413276 * w565278 * w744651 =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (w413276 * w565278 * w744651) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem w298991 {A ℓ w625294 w413276 w565278 H s w325677 : ℝ} (w671926 : 0 ≤ A) (w122429 : 0 ≤ ℓ) (w271105 : w625294 ≤ Real.exp ((A + 7) * ℓ))
    (w146387 : w413276 ≤ Real.exp (ℓ / 8)) (w376242 : w565278 ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp w325677)
    (w586426 : 0 ≤ w413276) (w815241 : 0 ≤ w565278) (w152520 : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * w325677) (w396579 : w325677 ≤ s * w325677) :
    w625294 * w413276 * w565278 * H ≤ Real.exp (3 * s * w325677) := by
  have h1 : w625294 * w413276 * w565278 * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp w325677 :=
    mul_le_mul (mul_le_mul (mul_le_mul w271105 w146387 w586426 (Real.exp_pos _).le) w376242 w815241 (by positivity)) hH w152520
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end w920300.Base.w061106
