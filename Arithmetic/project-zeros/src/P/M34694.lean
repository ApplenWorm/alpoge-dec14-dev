module

public import P.M72616

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

theorem w282843 {P : ℕ → ℝ → ℝ → Prop} {Δ Z h : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r 1 z)
    (step : ∀ r < N, ∀ α z, 30 * Δ ≤ z → z ≤ Z → 1 - r * h ≤ α → α ≤ 1 → P r α (z / 2 + Δ) →
      P (r + 1) (α - h) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r →
      ∃ α, 1 - r * h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₃ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₃)⟩
  | succ m ih =>
    intro hm z h₁ h₂ h₃
    have hr : 0 ≤ ((m + 1 : ℕ) : ℝ) * h := by positivity
    rcases le_total z (30 * Δ) with hz | hz
    · exact ⟨1, by linarith, le_rfl, base _ z h₁ hz⟩
    have hp : Δ * 1 ≤ Δ * (5 / 3) ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hΔ
    rw [pow_succ] at h₃
    obtain ⟨α, hα₁, hα₂, hP⟩ := ih (by omega) (z / 2 + Δ) (by linarith) (by linarith) (by linarith)
    refine ⟨α - h, ?_, by linarith, step m (by omega) α z hz h₂ hα₁ hα₂ hP⟩
    push_cast
    linarith

theorem w194994 (C₁ : ℝ) : ∀ᶠ s : Sc in v620471, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [w028810 (3 * |C₁| + 1), w580555] with s ht hp
  have w513829 : Real.exp s.t = s.J := Real.exp_log (by linarith [hp.2.1, hp.2.2])
  have hk₀ : (⌊s.t⌋₊ : ℝ) ≤ s.t := Nat.floor_le (by linarith)
  have hk₁ : s.t < ⌊s.t⌋₊ + 1 := Nat.lt_floor_add_one _
  have he := Real.exp_one_lt_d9
  have he₂ : Real.exp 2 ≤ (5 / 3) ^ 5 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hk := Real.add_one_le_exp (⌊s.t⌋₊ : ℝ)
  calc C₁ * s.J ≤ |C₁| * (Real.exp 1 * Real.exp ⌊s.t⌋₊) := by
        rw [← Real.exp_add, ← w513829]
        exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (abs_nonneg _)
    _ ≤ Real.exp ⌊s.t⌋₊ * Real.exp ⌊s.t⌋₊ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        nlinarith [abs_nonneg C₁]
    _ = Real.exp 2 ^ ⌊s.t⌋₊ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ ((5 / 3) ^ 5) ^ ⌊s.t⌋₊ := pow_le_pow_left₀ (Real.exp_pos _).le he₂ _
    _ ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_floor (by push_cast; linarith))

theorem w933005 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in v620471, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [w028810 5] with s ht
  have h₅ : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  have hc := Nat.le_ceil (s.t ^ κ)
  refine ⟨by exact_mod_cast h₅.trans hc, hc, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s.t ^ κ)]

def v670591 (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.w485201 (κ + 5) + r * (s.w485201 (κ + 6) + 2 * s.v066965 * √(v489123 s.v066965) / k + s.w485201 (κ + 5))

theorem w420325 {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ k r : ℝ, 0 < k →
    k ≤ 2 * s.t ^ κ → r ≤ 5 * s.t →
    k * (v670591 s κ k r + s.w485201 (κ + 6)) ≤ √(v489123 s.v066965) / (16 * √n * √s.t) := by
  filter_upwards [w028810 (1536 ^ 2 * n), w028810 1, w484879] with s ht ht₁ hw
  intro k r hk hk₂ hr
  have ht₀ : 0 < s.t := by linarith
  have he : ∀ m, s.w485201 m = s.t⁻¹ ^ m := fun _ => rfl
  have hη : 2 * s.v066965 = 2 * s.t⁻¹ ^ 2 := rfl
  set i := s.t⁻¹
  have hi₀ : 0 < i := inv_pos.2 ht₀
  have hti : s.t * i = 1 := mul_inv_cancel₀ ht₀.ne'
  have hi₁ : i ≤ 1 := inv_le_one_of_one_le₀ ht₁
  have hP : k * i ^ κ ≤ 2 := (mul_le_mul_of_nonneg_right hk₂ (pow_nonneg hi₀.le _)).trans_eq
    (by rw [mul_assoc, ← mul_pow, hti, one_pow, mul_one])
  have hP₀ : 0 ≤ k * i ^ κ := mul_nonneg hk.le (pow_nonneg hi₀.le _)
  have hE : k * (v670591 s κ k r + s.w485201 (κ + 6)) = k * i ^ κ * i ^ 5 + r * (k * i ^ κ * i ^ 6
      + 2 * i ^ 2 * √(v489123 s.v066965) + k * i ^ κ * i ^ 5) + k * i ^ κ * i ^ 6 := by
    simp only [v670591, he, hη]
    field_simp
    ring
  set a := √(v489123 s.v066965)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hB : 0 ≤ k * i ^ κ * i ^ 6 + 2 * i ^ 2 * a + k * i ^ κ * i ^ 5 := by positivity
  have h₅ := mul_le_mul_of_nonneg_right hr hB
  have h₄ : i ^ 5 ≤ i ^ 4 := pow_le_pow_of_le_one hi₀.le hi₁ (by norm_num)
  have h₆ : i ^ 6 ≤ i ^ 4 := pow_le_pow_of_le_one hi₀.le hi₁ (by norm_num)
  have w148147 : k * (v670591 s κ k r + s.w485201 (κ + 6)) ≤ 24 * i ^ 4 + 10 * i * a := by
    rw [hE]
    have h₁ := mul_le_mul_of_nonneg_left h₄ hP₀
    have h₂ := mul_le_mul_of_nonneg_left h₆ hP₀
    have h₃ := mul_le_mul_of_nonneg_right hP (pow_nonneg hi₀.le 4)
    linear_combination h₅ + (5 * k * i ^ κ * i ^ 5 + 10 * i * a + 5 * k * i ^ κ * i ^ 4) * hti
      + 6 * h₁ + h₂ + 12 * h₃
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hst : 0 < √s.t := Real.sqrt_pos.2 ht₀
  have w573381 : √(n : ℝ) * √s.t ≤ s.t / 1536 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have w731994 : √(n : ℝ) * √s.t * i ≤ 1 / 1536 :=
    (mul_le_mul_of_nonneg_right w573381 hi₀.le).trans_eq (by rw [div_mul_eq_mul_div, hti])
  have h₃ : i ^ 3 ≤ i := by nlinarith [pow_le_one₀ hi₀.le hi₁ (n := 2)]
  rw [le_div_iff₀ (by positivity)]
  calc k * (v670591 s κ k r + s.w485201 (κ + 6)) * (16 * √(n : ℝ) * √s.t)
        ≤ (24 * i ^ 4 + 10 * i * a) * (16 * √(n : ℝ) * √s.t) := by gcongr
    _ = 16 * (√(n : ℝ) * √s.t * i) * (24 * i ^ 3 + 10 * a) := by ring
    _ ≤ 16 * (1 / 1536) * (24 * i ^ 3 + 10 * a) := by gcongr
    _ ≤ a := by nlinarith [hw.1]

theorem w209968 (a : ℕ) : ∀ᶠ s : Sc in v620471, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ v670591 s (a + 3) k r + r * (1 / k) * √(v489123 s.v066965) ≤ s.w485201 a := by
  filter_upwards [w028810 4, w484879] with s ht hw
  intro k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have he : ∀ m, s.w485201 m = s.t⁻¹ ^ m := fun _ => rfl
  have hη : 2 * s.v066965 = 2 * s.t⁻¹ ^ 2 := rfl
  set i := s.t⁻¹
  have hi₀ : 0 < i := inv_pos.2 ht₀
  have hti : s.t * i = 1 := mul_inv_cancel₀ ht₀.ne'
  have hi₄ : i ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have hk₀ : 0 < k := (pow_pos ht₀ _).trans_le hk
  have hx₀ : 0 ≤ i ^ a := pow_nonneg hi₀.le _
  have hx₁ : i ^ a ≤ 1 := pow_le_one₀ hi₀.le (by linarith)
  have hq : 1 / k ≤ i ^ a * i ^ 3 := by
    rw [← pow_add, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos ht₀ _) hk
  have hq₀ : 0 ≤ 1 / k := one_div_nonneg.2 hk₀.le
  have hri : r * i ≤ 5 := by nlinarith
  have h₃ : i ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi₀.le hi₄ 3).trans_eq (by norm_num)
  have hrq : r * (1 / k) ≤ 5 * i ^ a * i ^ 2 := by
    calc r * (1 / k) ≤ r * (i ^ a * i ^ 3) := mul_le_mul_of_nonneg_left hq hr₀
      _ = r * i * (i ^ a * i ^ 2) := by ring
      _ ≤ 5 * (i ^ a * i ^ 2) := mul_le_mul_of_nonneg_right hri (by positivity)
      _ = _ := by ring
  refine ⟨by nlinarith, ?_⟩
  have hE : v670591 s (a + 3) k r + r * (1 / k) * √(v489123 s.v066965) = i ^ a * i ^ 8
      + r * i * (i ^ a * i ^ 8 + 2 * i * √(v489123 s.v066965) * (1 / k) + i ^ a * i ^ 7)
      + r * (1 / k) * √(v489123 s.v066965) := by
    simp only [v670591, he, hη]
    field_simp
    ring
  set w := √(v489123 s.v066965)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  rw [hE, he]
  have w660186 : 0 ≤ i ^ a * i ^ 8 + 2 * i * w * (1 / k) + i ^ a * i ^ 7 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hri w660186
  have h₂ : r * (1 / k) * w ≤ 5 * i ^ a * i ^ 3 := by
    calc r * (1 / k) * w ≤ r * (1 / k) * i := mul_le_mul_of_nonneg_left hw.2 (by positivity)
      _ = r * i * (1 / k) := by ring
      _ ≤ 5 * (i ^ a * i ^ 3) := mul_le_mul hri hq hq₀ (by norm_num)
      _ = _ := by ring
  have h₄ : i * w * (1 / k) ≤ 1 * 1 * (i ^ a * i ^ 3) := by gcongr <;> linarith [hw.2]
  have h₇ : i ^ 7 ≤ i ^ 3 := pow_le_pow_of_le_one hi₀.le (by linarith) (by norm_num)
  have h₈ : i ^ 8 ≤ i ^ 3 := pow_le_pow_of_le_one hi₀.le (by linarith) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h₇ hx₀, mul_le_mul_of_nonneg_left h₈ hx₀,
    mul_le_mul_of_nonneg_left h₃ hx₀]

theorem w673677 {j n z Δ q : ℝ} (w095346 : 0 ≤ j) (hj : j + 1 ≤ n) (hΔ : 0 ≤ Δ)
    (h₁ : z / 2 - 1 ≤ q) (h₂ : q ≤ z / 2) :
    (j + 1) * (z / 2 + Δ) + j * (z - q) + q ≤ (j + 1) * z + n * (Δ + 1) := by
  nlinarith [mul_nonneg w095346 (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 hj) hΔ]

theorem w506771 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in v620471,
    s.lam ^ c + s.lam ^ c' + s.v739766 * (n * (s.w637976 n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧
        s.v739766 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 3, ?_⟩
  filter_upwards [w607795, w537993 n (by omega : 1 ≤ C₀), w028810 1, w194841 3,
    w861565 (3 * n * (((n : ℝ) + 4) * C₀ + 22)) 1, w861565 6 1, w687751 (4 * n * |C₁|) 1,
    w687751 4 (c + c' + 3 + 1), w163605 1] with s hσ hD ht w016268 hln w187761 hJ₁ w328581 w513829
  simp only [pow_one] at hln w187761 hJ₁
  have hσ' : 0 ≤ s.v739766 ∧ s.v739766 ≤ s.lam := hσ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w462571 : ∀ m, 3 * s.lam ^ m ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) m]
  have hmono : ∀ {a b}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have w140021 : 0 ≤ s.lam ^ (c + c' + 3) := pow_nonneg (by linarith) _
  have w424931 : ∀ r : ℝ, r ≤ 5 * s.t → (r + 1) * s.lam ^ (c + c' + 3) ≤ s.lam ^ (c + c' + 3 + 1) :=
    fun r hr => by rw [pow_succ' _ (c + c' + 3)]; exact mul_le_mul_of_nonneg_right (by linarith) w140021
  refine ⟨?_, fun j z r hj hz hzJ hr => ⟨w424931 r hr, ?_⟩⟩
  · have w547519 : n * (s.w637976 n C₀ + 1) ≤ n * ((((n : ℝ) + 4) * C₀ + 22) * s.t) := by
      gcongr; nlinarith [hD.2.1]
    have h₁ : s.v739766 * (n * (s.w637976 n C₀ + 1)) ≤ s.lam * (s.lam / 3) :=
      mul_le_mul hσ'.2 (by nlinarith) (mul_nonneg hn (by linarith [hD.1])) (by linarith)
    linarith [w462571 c, w462571 c', w462571 2, hmono (by omega : c + 1 ≤ c + c' + 3),
      hmono (by omega : c' + 1 ≤ c + c' + 3), hmono (by omega : 2 + 1 ≤ c + c' + 3)]
  · have hC : 0 ≤ C₁ * s.J := hz.trans hzJ
    have h₁ : s.v739766 * j * z ≤ s.J / 4 * s.J :=
      calc s.v739766 * j * z = j * (s.v739766 * z) := by ring
        _ ≤ n * (s.v739766 * z) := mul_le_mul_of_nonneg_right hj (mul_nonneg hσ'.1 hz)
        _ ≤ n * (s.v739766 * (C₁ * s.J)) := by gcongr; exact hσ'.1
        _ ≤ n * (s.lam * (C₁ * s.J)) := by gcongr; exact  hσ'.2
        _ ≤ (n * s.lam * |C₁|) * s.J := by
            nlinarith [le_abs_self C₁, mul_nonneg (mul_nonneg hn (by linarith : (0 : ℝ) ≤ s.lam))
              (by linarith : (0 : ℝ) ≤ s.J)]
        _ ≤ s.J / 4 * s.J := by gcongr; linarith
    nlinarith [w424931 r hr]

end w357961.w080701.v645675
