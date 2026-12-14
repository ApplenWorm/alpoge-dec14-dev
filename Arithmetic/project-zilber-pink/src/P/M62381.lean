module
public import P.M71675
public import P.M56340
public import P.M94366
public import P.M48539

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086

open Real Filter

theorem w639770 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) :
    (Fintype.card w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
  have h1 := Module.finrank_eq_card_basis w.ω
  rw [NumberField.RingOfIntegers.rank] at h1
  have h2 := IsGalois.card_aut_eq_finrank ℚ L
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), h2, ← h1]

theorem w525077 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : w937835 L := by
  unfold w937835 w536640
  intro hW hH w144644 hC hR w307653 δ hδ hδ2
  obtain ⟨c, c', w879939, cH, hc, C, w001722⟩ := w621260 L hH w144644 hC hR w307653
  obtain ⟨A, hA1, hP⟩ := w564197 L hW c c' w879939 cH hc
  refine ⟨(A : ℝ), by exact_mod_cast hA1, fun B => ?_⟩
  obtain ⟨D, hD⟩ := hP ⌈B⌉₊
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hD
  have hb : 0 < 1 / 2 - δ := by linarith
  have w463900 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 8 : ℕ) : ℝ) hb).bound one_pos
  have h12 := (tendsto_rpow_atTop hb).eventually_ge_atTop 12
  have w402470 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    ((2 : ℝ) ^ (2 * A - 1))
  refine ⟨|C| * |D| ^ (2 * c + 8) + 24 * (8 * ⌈B⌉₊ + 10), ?_⟩
  filter_upwards [w463900, h12, w402470, eventually_ge_atTop (max (Real.exp 1) ((m₀ : ℝ) ^ 2)),
    eventually_ge_atTop (4 : ℝ)] with x hxl hx12 w716148 hx w501123
  intro q hq w004919 w713750 σ
  have he1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have w743647 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) he1
  have hx0 : 0 < x := by linarith
  have w736553 : 1 ≤ log x := by rw [Real.le_log_iff_exp_le hx0]; exact he1
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx1
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  have hsr : √x = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have w387345 : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have w344415 : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt w501123
  have w978027 : (m : ℝ) ≤ x := by nlinarith
  have w086756 : (m : ℝ) ≤ 2 * √x := by linarith
  have w573379 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have w172518 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt w743647
    exact_mod_cast h.trans w387345
  have hqp : q.Prime := hq.1
  let q₀ : Nat.Primes := ⟨q, hqp⟩
  have hq₀ : ((q₀ : ℕ) : ℝ) = (q : ℝ) := rfl
  have w423175 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have w190203 : (0 : ℝ) ≤ q := by linarith
  have hxA : x ^ (A : ℝ) = √x ^ (2 * A) := by
    rw [Real.rpow_natCast, pow_mul, sq_sqrt hx0.le]
  have hlo : (m : ℝ) ^ (2 * A - 1) ≤ q₀ := by
    rw [hq₀]
    refine le_trans ?_ (le_trans (le_of_eq hxA.symm) w004919)
    have hA' : 2 * A = (2 * A - 1) + 1 := by omega
    calc (m : ℝ) ^ (2 * A - 1) ≤ (2 * √x) ^ (2 * A - 1) := pow_le_pow_left₀ hm0.le w086756 _
      _ = (2 : ℝ) ^ (2 * A - 1) * √x ^ (2 * A - 1) := mul_pow _ _ _
      _ ≤ √x * √x ^ (2 * A - 1) :=
          mul_le_mul_of_nonneg_right (hsr ▸ w716148) (pow_nonneg hs0 _)
      _ = √x ^ (2 * A) := by rw [← pow_succ', ← hA']
  have hxB : x ^ B ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by
    calc x ^ B ≤ x ^ ((⌈B⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil B)
      _ = x ^ ⌈B⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((m : ℝ) ^ 2) ^ ⌈B⌉₊ := pow_le_pow_left₀ hx0.le w573379 _
      _ = (m : ℝ) ^ (2 * ⌈B⌉₊) := (pow_mul _ _ _).symm
  have hhi : (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by rw [hq₀]; exact w713750.trans hxB
  obtain ⟨w, P, w314401⟩ := hm₀ m w172518 q₀ hq hlo hhi
  have hw1 : (q : ℝ) * (1 - 6 / (m : ℝ)) ≤ Real.exp (P.Lp * P.g.η) := P.w497348.1
  have w503105 : Real.exp (P.Lp * P.g.η) ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) := P.w497348.2
  have hxd : x * x ^ (-δ) = x ^ (1 / 2 - δ) * √x := by
    rw [hsr, ← rpow_add hx0, show (1 : ℝ) / 2 - δ + 1 / 2 = 1 + -δ by ring, rpow_add hx0, rpow_one]
  have w911673 : (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 6 * m) := by
    field_simp
  have h4 : (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 4 * m) := by
    field_simp
  have w969662 : ((m : ℝ) - √x) * ((m : ℝ) + √x) ≤ 1 * ((m : ℝ) + √x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w220255 : (m : ℝ) ^ 2 - 4 * m ≤ x := by nlinarith
  have w829658 : x - x * x ^ (-δ) ≤ (m : ℝ) ^ 2 - 6 * m := by
    rw [hxd]
    have w893897 : 12 * √x ≤ x ^ (1 / 2 - δ) * √x := mul_le_mul_of_nonneg_right hx12 hs0
    linarith
  have w175178 : ((q : ℝ) * x) ^ 2 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg w190203 hx0.le) (mul_le_mul_of_nonneg_left w573379 w190203) 2
  refine ⟨((q : ℝ) * (m : ℝ) ^ 2) ^ 2, w175178, Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2, ?_, ?_, ?_⟩
  · calc (q : ℝ) * x * (1 - x ^ (-δ)) = q * (x - x * x ^ (-δ)) := by ring
      _ ≤ q * ((m : ℝ) ^ 2 - 6 * m) := mul_le_mul_of_nonneg_left w829658 w190203
      _ = (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 := w911673.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  · calc Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right w503105 (sq_nonneg _)
      _ = q * ((m : ℝ) ^ 2 - 4 * m) := h4
      _ ≤ q * x := mul_le_mul_of_nonneg_left w220255 w190203
  have w800729 : ∀ p, 0 ≤ w761053 L σ p ∧ w761053 L σ p ≤ 1 := fun p =>
    ⟨(w883580.w001988 L).1 σ p,
      le_trans (Finset.single_le_sum (fun c _ => (w883580.w001988 L).1 c p) (Finset.mem_univ σ))
        ((w883580.w001988 L).2.1 p)⟩
  have w081952 : 1 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (m : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ (q : ℝ) * (m : ℝ) ^ 2 := mul_le_mul w423175 (one_le_pow₀ hm1) zero_le_one w190203
    exact one_le_pow₀ h1
  have w399197 := w614371 (x' := Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2) w800729 hx1 w387345 hms w081952
  have hat : ∑ p ∈ Finset.Iic ⌊((q : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, w761053 L σ p * Real.log p *
          (w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            w873176 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q + C * P.ℓ ^ (2 * c + 8) / m := w001722 w m q₀ P σ
  rw [w639770 w] at hat
  have w788689 : 2 ≤ P.ℓ := P.w698387
  have w315369 : 0 ≤ P.ℓ ^ (2 * c + 8) := pow_nonneg (by linarith) _
  have w670494 : P.ℓ ≤ |D| * log x :=
    w314401.trans (mul_le_mul (le_abs_self D) (log_le_log hm0 w978027) (log_nonneg hm1) (abs_nonneg D))
  have hL : log x ^ (2 * c + 8) ≤ x ^ (1 / 2 - δ) := by
    have w246520 : 0 ≤ log x := by linarith
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg w246520 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have w462571 : P.ℓ ^ (2 * c + 8) ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 8) ≤ (|D| * log x) ^ (2 * c + 8) := pow_le_pow_left₀ (by linarith) w670494 _
      _ = |D| ^ (2 * c + 8) * log x ^ (2 * c + 8) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hsplit : ∀ a : ℝ, a * x ^ (1 / 2 - δ) / √x = a * x ^ (-δ) := by
    intro a
    rw [hsr, mul_div_assoc, ← rpow_sub hx0, show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
  have w936455 : 0 < √x := by linarith
  have w400209 : C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by
    calc C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * P.ℓ ^ (2 * c + 8) / √x :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) w315369) hm0.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) w315369) w936455 w387345)
      _ ≤ |C| * (|D| ^ (2 * c + 8) * x ^ (1 / 2 - δ)) / √x := by gcongr
      _ = |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by rw [← mul_assoc, hsplit]
  have hqm : (q : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := w713750.trans hxB
  have w672429 : log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ (4 * ⌈B⌉₊ + 4) * log x := by
    have w776354 : ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by
      calc ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) ^ (2 * ⌈B⌉₊) * (m : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hqm (sq_nonneg _)) 2
        _ = (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by ring
    calc log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ log ((m : ℝ) ^ (4 * ⌈B⌉₊ + 4)) :=
          log_le_log (by linarith) w776354
      _ = (4 * ⌈B⌉₊ + 4) * log m := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (4 * ⌈B⌉₊ + 4) * log x := mul_le_mul_of_nonneg_left (log_le_log hm0 w978027) (by positivity)
  have w194647 : log x ≤ x ^ (1 / 2 - δ) := (le_self_pow₀ w736553 (by omega)).trans hL
  have w238992 : 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := by
    calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
          24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) / √x := by
          refine div_le_div_of_nonneg_right ?_ hs0
          have hB0 : (0 : ℝ) ≤ ⌈B⌉₊ := Nat.cast_nonneg _
          have hb' : (8 * (⌈B⌉₊ : ℝ) + 10) * log x = 2 * ((4 * ⌈B⌉₊ + 4) * log x) + 2 * log x := by ring
          have ha : 2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2 ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * log x := by
            rw [hb']
            linarith
          have hb2 : (8 * (⌈B⌉₊ : ℝ) + 10) * log x ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_left w194647 (by positivity)
          calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) ≤
                24 * ((8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ)) := by linarith
            _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) := by ring
      _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := hsplit _
  linarith

end w883580.Field.v690086
