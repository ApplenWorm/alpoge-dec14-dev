module
public import P.M26065
public import P.M52190
public import P.M07908
public import P.M44134
public import P.M79322
public import P.M04475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

namespace w549307

theorem w608136 (g : w566519) {m : ℕ} (i₀ kl w202795 : ℕ) (hK : i₀ + w202795 ≤ g.K) (α : w536022 1 m) :
    g.w616240 (v193216.w715442 g (κ := 1) i₀ kl w202795 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold v193216.w715442
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i' = i
    · subst h
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h (w920300.v359527.w500173.w458670 h' hμ)),
        Set.indicator_of_notMem (fun h' => h (w920300.v359527.w500173.w458670 h' hμ'))]
  · unfold v193216.w715442
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_of_notMem (hμ i (by have := (Finset.mem_Ico.1 hi).2; omega)), mul_zero]

theorem w968214 (g : w566519) {m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 1 m) (j : ℕ) (μ : ℝ) :
    v193216.w715442 g (κ := 1) i₀ kl w202795 α j μ ≤ 1 := by
  unfold v193216.w715442
  have hc : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · refine div_le_one_of_le₀ ?_ (by positivity)
        have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
        exact h1.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hex : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      exact hc i
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun h => hb (w920300.v359527.w500173.w458670 h hμ)), mul_zero]
    · intro h
      exact absurd hi h
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (hex i hi), mul_zero]]
    exact zero_le_one

theorem w106292 (Y : ℝ) (n : ℕ) (hn : 1 ≤ n) : Y ^ n ≤ Real.exp (n * Real.log Y) := by
  rcases eq_or_ne Y 0 with h | h
  · subst h
    rw [zero_pow (by omega)]
    exact (Real.exp_pos _).le
  · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
      _ = Real.exp (n * Real.log Y) := by
        rw [← Real.log_abs, ← Real.exp_log (pow_pos (abs_pos.2 h) n), Real.log_pow]

end w549307

set_option maxHeartbeats 800000 in
theorem w265185 (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce D : ℕ, ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ kl : ℕ), kl ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (q q' N₁ R : ℕ) (_ : NeZero q) (_ : NeZero q') (_ : NeZero N₁) (_ : w.w514595 sc q (w501028 g f))
      (_ : ∀ α : Unit × Fin (m + 1), w.w514595 sc N₁ (v193216.w715442 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Θ ^ ((D : ℝ) * Θ) ≤ N₁ ∧ (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      Real.log q ≤ (D + c₂) * Θ ^ 3 ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ ∧
      (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 3 := by
  refine ⟨0, fun ce D => ?_⟩
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 w158879 ce
  refine ⟨cF + D + 22, fun c hc => ?_⟩
  intro w sc g w106278 hW hG w889606 _ he Θ r m k hm w062960 hrn w156941 hΘ w671688 w981415 w813904 _ ϖ i₀ kl _ hK hϖ f w044520 hft
  have w450995 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w889606.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w814361 := g.w751549
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have hB1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have hB0 : 0 < g.β * sc.T := by linarith
  have w154330 : Real.log sc.T ≤ Θ := by
    have := Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w195375)
    linarith
  have hτ : g.β⁻¹ ≤ sc.τ := w106278.1.2
  have w551961 : 0 < sc.τ := lt_of_lt_of_le (inv_pos.2 w814361) hτ
  have w607208 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ w551961 w814361).2 hτ
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w691835 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos w423507).trans (by linarith)
  have w963039 : Θ ≤ Θ ^ 2 := by nlinarith
  have w134156 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have w904562 : (0 : ℝ) ≤ cF := Nat.cast_nonneg cF
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have eB : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log hB0]
    exact Real.exp_le_exp.2 w813904
  have eT : sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log w404670]
    exact Real.exp_le_exp.2 w154330
  have w679729 : sc.Y ^ sc.n ≤ Real.exp Θ :=
    (w549307.w106292 _ _ sc.w098468).trans (Real.exp_le_exp.2 w981415)
  have w023439 : 1 ≤ Θ ^ ((D : ℝ) * Θ) := Real.one_le_rpow w650868 (mul_nonneg hD0 w423507.le)
  have w398151 : (D : ℝ) * Θ ^ 2 ≤ ((D : ℝ) + cF + 2) * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have w188036 : Θ ^ ((D : ℝ) * Θ) ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    rw [Real.rpow_def_of_pos w423507]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left w691835 (mul_nonneg hD0 w423507.le)
    linarith
  have w748718 : (g.β * sc.T) ^ cF ≤ Real.exp (cF * Θ) := by
    calc (g.β * sc.T) ^ cF ≤ Real.exp Θ ^ cF := pow_le_pow_left₀ hB0.le eB cF
      _ = Real.exp (cF * Θ) := (Real.exp_nat_mul Θ cF).symm
  have eA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 := mul_le_mul w679729 w748718 (pow_nonneg hB0.le _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left w963039 w904562
    nlinarith
  have eZ : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ 10 * Real.exp Θ * sc.T :=
      mul_le_mul_of_nonneg_right (by linarith) w404670.le
    have h2 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp Θ * sc.T / sc.τ := div_le_div_of_nonneg_right h1 w551961.le
    have h3 : 10 * Real.exp Θ * sc.T / sc.τ ≤ 10 * Real.exp Θ * (sc.T * g.β) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w607208 w404670.le) (by positivity)
    have h4 : sc.T * g.β ≤ Real.exp Θ := by linarith
    have h5 : Real.exp Θ * Real.exp Θ ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg Θ])
    linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos Θ).le]
  have w400209 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := Real.one_le_exp (by positivity)
  have w004449 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := one_le_mul_of_one_le_of_one_le w400209 w400209
  have hM1 : 1 ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := le_trans w023439 (le_trans (le_max_left _ _) (le_max_left _ _))
  have w076059 : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) :=
    max_le (max_le (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)]) (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)])) eZ
  set N₁ : ℕ := ⌈max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)⌉₊ with hN₁
  have hMN : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ N₁ := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans hM1 hMN
  have w424831 : (N₁ : ℝ) ≤ 2 * max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) by linarith)
    linarith
  set q' : ℕ := ⌈(N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ)⌉₊ with hq'
  have w410287 : (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' := Nat.le_ceil _
  have w264609 : (N₁ : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) := le_mul_of_one_le_right (by linarith) w023439
  have w873650 : (q' : ℝ) ≤ 40 * (Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2)) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) by linarith)
    have h2 := mul_le_mul (show (N₁ : ℝ) ≤ 20 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) by linarith) w188036 (by linarith) (by positivity)
    linarith
  set q : ℕ := ⌈(q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10⌉₊ with hq
  have w402867 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q := Nat.le_ceil _
  have w566230 : (q' : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have h4 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h3 h2
    have := le_mul_of_one_le_right (Nat.cast_nonneg q' : (0 : ℝ) ≤ q') h4
    linarith
  have w650272 : (q : ℝ) ≤ 2 * ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 by linarith)
    linarith
  have w094685 : (1 : ℝ) ≤ q := by linarith
  have w665042 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))]
  have w854262 : (N₁ : ℝ) ≤ q := by linarith
  have w508974 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have f1 : (3 : ℝ) ^ r ≤ Real.exp 2 ^ r := pow_le_pow_left₀ (by norm_num) w508974 r
  have f2 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have w207706 : sc.T ^ 10 ≤ Real.exp Θ ^ 10 := pow_le_pow_left₀ w404670.le eT 10
  have m1 := mul_le_mul w873650 f1 (by positivity) (by positivity)
  have w066881 := mul_le_mul m1 f2 (by positivity) (by positivity)
  have w894543 := mul_le_mul w066881 w207706 (by positivity) (by positivity)
  have hXe : Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 = Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have h80 : (80 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 7
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have w221290 : (q : ℝ) ≤ Real.exp (7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ)) := by
    rw [Real.exp_add, ← hXe]
    have := mul_le_mul_of_nonneg_right h80 (show 0 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 by positivity)
    linarith
  have w142431 : Real.log q ≤ 7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    have := Real.log_le_log (by linarith) w221290
    rwa [Real.log_exp] at this
  push_cast at w142431
  have w796052 : Real.log q ≤ ((D : ℝ) + (cF + D + 22 : ℕ)) * Θ ^ 3 := by
    push_cast
    have a1 := mul_le_mul_of_nonneg_left w134156 hD0
    have a2 := mul_le_mul_of_nonneg_left w134156 w904562
    have a3 := mul_nonneg hD0 (sq_nonneg Θ)
    have w560602 := mul_nonneg w904562 (sq_nonneg Θ)
    linarith
  have w462571 : (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ c := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (c - 3)
    have hcast : ((c - 3 : ℕ) : ℝ) = (c : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, show 1 + (Θ - 1) = Θ by ring] at hb
    have w832365 := mul_le_mul_of_nonneg_left (show (99 : ℝ) ≤ Θ - 1 by linarith) (show (0 : ℝ) ≤ (c : ℝ) - 3 by linarith)
    have w524755 : (2 * c : ℝ) ≤ Θ ^ (c - 3) := by linarith
    calc (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ (c - 3) * Θ ^ 3 := mul_le_mul_of_nonneg_right w524755 (pow_nonneg w423507.le 3)
      _ = Θ ^ c := by rw [← pow_add]; congr 1; omega
  have w670925 : Real.log q ≤ sc.T := by
    have h1 : ((D : ℝ) + (cF + D + 22 : ℕ)) ≤ 2 * c := by
      have : D + (cF + D + 22) ≤ 2 * c := by omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg w423507.le 3)
    linarith
  have w587115 : Real.log N₁ ≤ sc.T := le_trans (Real.log_le_log (by linarith) w854262) w670925
  have w190203 : q ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q)).ne'
  have w944487 : q' ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q')).ne'
  have w595136 : N₁ ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < N₁)).ne'
  haveI : NeZero q := ⟨w190203⟩
  haveI : NeZero N₁ := ⟨w595136⟩
  have w143720 : w386538 cF sc g sc.T := w920300.v359527.w134787.w377994.w451129 (by omega) hW
  have w927910 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hB1 (by omega)) hG
  obtain ⟨J₁⟩ := hF w sc g w143720 w927910 he hτ (w501028 g f) q (w920300.w322900.w035634 g f w044520)
    (w920300.v359527.w500173.w755395 g f) (w920300.v359527.w500173.w334869 g f) w665042 w670925
  have w328581 : ∀ α : Unit × Fin (m + 1),
      Nonempty (w.w514595 sc N₁ (v193216.w715442 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))) := fun α =>
    hF w sc g w143720 w927910 he hτ _ N₁ (w172477 g (by omega) i₀ kl _ _) (w549307.w608136 g i₀ kl _ hK _)
      (w549307.w968214 g i₀ kl _ _) (by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))])
      w587115
  have w354342 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ g.w890138.le)) hW.2.1
    exact_mod_cast (show i₀ ≤ g.K by omega)
  have w489823 : g.β * sc.T ≤ sc.G := by
    have := pow_le_pow_right₀ hB1 (show 1 ≤ c by omega)
    rw [pow_one] at this
    linarith
  have w482701 : (ϖ : ℝ) ≤ 2 / 5 * sc.G := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left w354342 w814361.le
    linarith
  have w688451 : 2 ≤ sc.G := by
    have w754179 : (10 : ℝ) ^ 1 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at w754179
    have w957931 : (10 : ℝ) ≤ sc.T := le_trans w754179 w889606.1
    have := le_mul_of_one_le_left w404670.le w195375
    linarith
  have w626430 : sc.G ≤ sc.G ^ 3 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have w129874 : (ϖ : ℝ) * sc.G ^ 2 ≤ 2 / 5 * sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right w482701 (sq_nonneg sc.G)
    linarith
  have hR := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * sc.G ^ 2 by positivity)
  refine ⟨q, q', N₁, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, ⟨w190203⟩, ⟨w944487⟩, ⟨w595136⟩, J₁, fun α => (w328581 α).some,
    by linarith [le_trans (le_max_left _ _) (le_max_left (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))], w410287, w402867, w796052, ?_, ?_, Nat.le_ceil _, by linarith⟩
  · have w921384 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ q' := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ w551961] at w921384
    linarith
  · have w799734 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ N₁ := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ w551961] at w799734
    linarith

end w920300.v359527.w664613
