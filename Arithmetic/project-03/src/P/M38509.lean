module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem w577790 {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem w404107 (hL : w658551) (hB : w895455) (d t : ℕ) : w222283 1 d t d := by
  intro F _ _ hd σ α x w713276
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at w713276 ⊢
  have hα : α 0 ≠ 0 := by intro h; apply w713276; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply w713276; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ w646365 x := hB.2 1 x hx
  obtain ⟨_, w066438⟩ := hB.1 F 1 α
  have w980278 := hL F σ (α 0) hα
  rw [hd] at w980278
  have w619250 : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [w619250] at w980278
  have w836248 : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have w462571 : w646365 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ w819823 α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * w819823 α ≤ (d : ℝ) * w802410 α :=
    mul_le_mul_of_nonneg_left (show w819823 α ≤ w802410 α by linarith) (Nat.cast_nonneg d)
  have w354342 : Real.exp (-((d : ℝ) * w802410 α)) ≤ Real.exp (-((d : ℝ) * w819823 α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * w802410 α)) * w646365 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * w802410 α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * w819823 α)) := by rw [mul_one]; exact w354342
    _ ≤ ‖σ (α 0)‖ := w980278
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) w836248

theorem w844435 (hQ : w243343 A) (hL : w658551) (hC : w455368) (hE : w630229)
    (hF : w907679) (hB : w895455) (m d t : ℕ) (ih : w222283 (m + 1) d t (w524820 A (m + 1) d t)) :
    w222283 (m + 2) d t (w524820 A (m + 2) d t) := by
  intro F _ _ hd σ α x w713276
  have w847429 : w524820 A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (w524820 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with w880091
  set a' : ℕ := w524820 A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at w713276
  have hs1 : 1 ≤ w646365 x := hB.2 _ x hx
  obtain ⟨hα0, w066438⟩ := hB.1 F _ α
  set hh := w802410 α with w502788
  have w420040 : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply w713276; simp [h]
  obtain ⟨hind, w858022, w728137⟩ := hF F (m + 2) α i₀ hi₀
  set w164232 := ‖∑ i, σ (α i) * (x i : ℂ)‖ with w328808
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w076856 : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have w667909 : (0 : ℝ) ≤ (w524820 A (m + 2) d t : ℝ) * hh := by positivity
  by_cases w740289 : w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ w164232
  · have w603626 : Real.exp (-((w524820 A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((w524820 A (m + 2) d t : ℝ) * hh)) * w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ w164232 := by rw [one_mul]; exact w740289
  push_neg at w740289
  have w923905 : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (w455976 α (w893885 i₀ i) j) * (x j : ℂ)‖ ≤
      w646365 x ^ (-e) := by
    calc _ ≤ w164232 * w646365 x ^ (m + 2 - 1) := w728137 σ x
      _ ≤ w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * w646365 x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right w740289.le (by positivity)
      _ = w646365 x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases w619423 : (Q : ℝ) * w682728 (w455976 α) < Real.log (w646365 x)
  · obtain ⟨y, hy0, hyx, w791214⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (w455976 α) (w893885 i₀) hind x hx w923905 w619423
    rw [w858022] at w791214
    obtain ⟨α', x', hsum', w919654, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have w107972 : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← w577790, ← w577790, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := w107972 ▸ w713276
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have w497691 : 1 ≤ w646365 x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [w107972] at key
    refine le_trans ?_ key
    obtain ⟨_, w734313⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ w646365 y := hB.2 _ y hy0
    have w203211 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have w869344 : Real.log (2 * w646365 y) = Real.log 2 + Real.log (w646365 y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : w802410 α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : w802410 α' = hh + (w819823 α' - w819823 α) := by simp only [w502788, w802410]; ring
      rw [hdiff]
      have w261472 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ w524820 A (m + 2) d t := by
      rw [w847429]; exact_mod_cast le_max_right _ _
    have w354342 : Real.exp (-((w524820 A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * w802410 α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * w802410 α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (w524820 A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have w462571 : w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ w646365 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ w646365 x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ w646365 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) w919654 (by push_cast; linarith)
    exact mul_le_mul w354342 w462571 (by positivity) (by positivity)
  · push_neg at w619423
    rw [w858022] at w619423
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply w713276; rw [← w577790, h, map_zero]
    have w980278 := hL F σ _ hβ
    rw [w577790, hd] at w980278
    have w553929 := hC F (m + 2) α x hx
    have w555781 : Real.log (((m + 2 : ℕ) : ℝ) * w646365 x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (w646365 x) := Real.log_mul (by positivity) (by linarith)
    rw [w555781] at w553929
    have w496657 : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have w371883 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) w420040
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ w524820 A (m + 2) d t := by
      rw [w847429]; exact_mod_cast le_max_left _ _
    push_cast at hmax w496657 w371883 w553929
    have h1 : w819823 ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * w819823 ![∑ i, α i * (x i : F)] ≤ (w524820 A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * w819823 ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (w524820 A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((w524820 A (m + 2) d t : ℝ) * hh)) * w646365 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((w524820 A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * w819823 ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ w164232 := w980278

theorem w147813 (hQ : w243343 A) (hL : w658551) (hC : w455368) (hE : w630229)
    (hF : w907679) (hB : w895455) : w607082 (w524820 A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x w713276; simp at w713276
  | succ m =>
    induction m with
    | zero => exact w404107 hL hB d t
    | succ m ih => exact w844435 hQ hL hC hE hF hB m d t ih

end w439130.v447140.v804606
