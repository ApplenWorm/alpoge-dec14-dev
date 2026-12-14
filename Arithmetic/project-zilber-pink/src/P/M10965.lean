module
public import P.M52190
public import P.M17167
public import P.M28970
public import P.M64688

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580

open Real Filter

theorem w698191 (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem w148325 {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (w387345 : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (w512847 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          w873176 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have w399197 := w949344 (κ := w873176)
    (fun y₀ y₁ h₀ h₁ => w365342 h₀ h₁) hx0 hlo hhi w512847
  rw [w698191, w698191, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) w399197
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem w525077 : w937835 := by
  unfold w937835 w870938
  intro hW hH w144644 hC hR δ hδ
  obtain ⟨c, c', w879939, cH, hc, C, w001722⟩ := w059315 hW hH w144644 hC hR
  obtain ⟨D, m₀, hP⟩ := w737144 c c' w879939 cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have w463900 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [w463900, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have w501123 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have w743647 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have w344415 : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt w501123
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have w387345 : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have w978027 : (m : ℝ) ≤ x := by nlinarith
  have w573379 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have w172518 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt w743647
    exact_mod_cast h.trans w387345
  obtain ⟨P, w314401⟩ := hP m w172518
  have w978798 : 2 ≤ Real.exp (P.L * P.g.η) := P.w406701
  have w560380 : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have w081952 : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 w978798) (sq_nonneg (m : ℝ))]
  have w399197 := w148325 (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) w387345 hms w081952
  have hat := w001722 m P
  have w137697 : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left w573379 w560380.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log w560380 h
  have w788689 : 2 ≤ P.ℓ := P.w698387
  have w315369 : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have w283460 : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have w670494 : P.ℓ ≤ |D| * log x :=
    w314401.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 w978027) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have w246520 : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg w246520 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have w462571 : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) w670494 _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.w319990).trans P.w394508
  have w936455 : 0 < √x := by linarith
  have w400209 : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) w315369) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) w315369) w936455 w387345)
  have w238992 : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add w400209 w238992
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end w883580
