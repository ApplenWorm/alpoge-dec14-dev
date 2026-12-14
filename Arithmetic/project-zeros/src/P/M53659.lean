module

public import P.M03453
public import P.M94009

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w452902

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w511931 : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {q₁ w397086 q₂ : ℕ} [NeZero q₁] [NeZero w397086] [NeZero q₂],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ w397086 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q w272274 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < w272274 ∧
      4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * w397086 ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      w683295 ≤ Real.log w272274 ∧ Real.log w272274 + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log w272274 ≤ US ∧
      2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log w397086 ∧ w683295 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      w683295 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero w272274], Nonempty (∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η))

private theorem w397840 {T Θ : ℝ} (hT : 1 ≤ T) (w154330 : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left w154330 k.cast_nonneg)

private theorem w445223 {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem w439839 {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (w154330 : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (w805536 : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (w573712 : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have w262360 : 0 ≤ Real.log T := Real.log_nonneg hT
  have w423507 : 0 ≤ Θ := le_trans w262360 w154330
  have hT' := w397840 hT w154330 2
  have w754179 : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh w805536
  have w307765 : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ w307765

private theorem w788437 (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem w675211 {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (w154330 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (w573712 : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (w307765 : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := w788437 r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := w397840 hT w154330 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem w629502 {T u Θ h Q : ℝ} (hT : 1 ≤ T) (w154330 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (w573712 : 100 * Θ ≤ u) (w805536 : h ≤ Real.exp u) (w307765 : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := w397840 hT w154330 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem w066991 {T u Θ h τ Y z U US w683295 zc C' : ℝ} {n r' q₁ w397086 q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (w573712 : 100 * Θ ≤ u) (w154330 : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (w414705 : w683295 ≤ u) (w570767 : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (w265392 : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (w405886 : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * w397086 ≤ q₁) (w803027 : (q₂ : ℝ) * T ^ 10 ≤ w397086)
    (w775721 : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (w767934 : Real.log q₁ ≤ z) :
    ∃ Q₂ Q w272274 : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < w272274 ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ w272274 ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * w397086 ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      w683295 ≤ Real.log w272274 ∧ Real.log w272274 + Real.log h + 40 * Real.log T ≤ US ∧ Real.log w272274 ≤ US ∧
      2 * Real.log w272274 ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log w397086 ∧ w683295 ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      w683295 ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have w262360 : 0 ≤ Real.log T := Real.log_nonneg hT
  have w463998 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have w333658 : 0 ≤ z := le_trans (Real.log_nonneg w463998) w767934
  have w423507 : 0 ≤ Θ := le_trans w333658 hz
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have w554280 : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have w531548 : (0 : ℝ) ≤ w397086 := Nat.cast_nonneg _
  have w766332 : (w397086 : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left w531548 w554280) w405886
  have w958330 : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr w767934
  have w056946 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have w474527 : (q₂ : ℝ) ≤ w397086 := le_trans (le_mul_of_one_le_right (by linarith) w957931) w803027
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have w805536 : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ w570767
  obtain ⟨w201064, w900818, w941211, w271784, w829624⟩ := w445223 (x := 3 * u) (by linarith)
  obtain ⟨w307765, w328297, w109546, w124634, w565773⟩ := w445223 (x := 6 * u) (by linarith)
  obtain ⟨w671926, w078355, w074023, w075023, w385642⟩ := w445223 (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have w782290 : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, w201064, w307765, w671926, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (w675211 hT w154330 hu w573712 hr' (Nat.cast_nonneg _) w109546) w078355
  · exact le_trans (w629502 hT w154330 hu w573712 w805536 (Nat.cast_nonneg _) w941211) w328297
  · have w807069 : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (w397086 : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans w766332 w958330
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := w328297
  · have w205058 : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) w328297
    exact w439839 hT w154330 hY hh w805536 hτ hu w573712 w205058
  · exact w439839 hT w154330 hY hh w805536 hτ hu w573712 w900818
  · linarith
  · have w932746 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← w265392]
    linarith
  · exact le_trans w775721 (Real.log_le_log (by linarith) w474527)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans w474527 w766332)) w767934
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ w397086 := w803027
      _ ≤ Real.exp z := le_trans w766332 w958330
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := w900818

theorem w822697 : w511931 := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc q₁ w397086 q₂ _ _ _ hN hR w405886 w803027 w781084 w775721 w767934
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : Real.log sc.T ≤ Θ := hR.env.w943696
  have w196554 : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.w350050.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have w285456 : (100 : ℝ) ≤ Θ := le_trans w196554 w154330
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with w428303
  have w472762 : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.w412723
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w423507]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have w155282 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w963039 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg w423507 (sub_nonneg.mpr w285456)]
  have w850548 : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [w428303, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w265392 : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [w428303, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hR.env.w935568
  have w767044 : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have w772902 : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have w463900 : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.w935568
    have w262360 : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.w107826]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.w098468; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.w848283
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.w883062
  have w414705 : w683295 ≤ u := le_trans hR.w788589 (by linarith)
  obtain ⟨Q₂, Q, w272274, hQ₂, hQ, w556976, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190, h12, h13, w428469, w147580⟩ :=
    w066991 (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') w857782 (by linarith) (by nlinarith) w154330 hR.w776342 hR.w687568 w414705
      (le_trans hR.w107826 (by rw [w428303])) w767044 hR.env.w669941 hY hC hU hR.w211571 w265392
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) w405886 w803027 w775721 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) w767934
  refine ⟨Q₂, Q, w272274, hQ₂, hQ, w556976, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190, h12, h13, w428469, w147580, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.w746093 (w772776 (β := β) h η k₀ x)
    (w135500 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 w272274 w911673 w376869)⟩

end w920300.v468098.w452902
