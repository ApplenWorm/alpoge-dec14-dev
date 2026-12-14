module

public import P.M65327

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w732021

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244
theorem w568162 {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have w646646 : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr w646646, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one w646646.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr w646646
    have w104236 : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) w646646.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem w104171 {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (w344415 : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have w391890 : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have w905690 : s ≤ u := by
    have := Real.sqrt_le_sqrt w344415
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have w463900 : Real.log S₁ = 2 * Real.log u := by
    rw [← w391890, Real.log_pow]; push_cast; ring
  have w667311 := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have w289781 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have w347544 : 400 * Real.log u ≤ u := by linarith
  rw [w463900]
  nlinarith [mul_le_mul_of_nonneg_right w905690 w289781, mul_le_mul_of_nonneg_left w347544 hu0]

theorem w872002 {S₁ w480636 s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ w480636) (hδ1 : w480636 ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / w480636)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have w831488 : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have w931515 : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have w777132 : -Real.log S₁ ≤ Real.log w480636 := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have w361782 : Real.log (s / w480636) = Real.log s - Real.log w480636 := Real.log_div hs0.ne' w522544.ne'
  have w262360 : 0 ≤ 1 + Real.log (s / w480636) := by
    have h1 : 1 ≤ s / w480636 := (one_le_div w522544).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have w161208 : 1 + Real.log (s / w480636) ≤ 1 + 2 * Real.log S₁ := by rw [w361782]; linarith
  have h1 : θ * (s * (1 + Real.log (s / w480636))) ≤ s * (1 + Real.log (s / w480636)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le w262360) hθ
    · have : θ * (s * (1 + Real.log (s / w480636))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le w262360)
      linarith [mul_nonneg hs0.le w262360]
  have h2 : s * (1 + Real.log (s / w480636)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left w161208 hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le w831488
  have e : 20 * θ * s * (1 + Real.log (s / w480636)) = 20 * (θ * (s * (1 + Real.log (s / w480636)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have w694113 : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, w694113]
  linarith

theorem w772628 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (w112801 : P.v364617 m k₀ k₁) :
    w189047.v364617 (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := w112801
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k w713276
    apply h4 j k
    intro h0
    apply w713276
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem w394659 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (w112801 : P.v364617 m k₀ k₁) :
    w189047.v364617 (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := w112801
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k w713276
    apply h4 j k
    intro h0
    apply w713276
    simp [h0]

theorem w959974 (P : w189047) (h η : ℝ) (θ : ℝ≥0) :
    w189047.w321324 (fun j k => P j k - θ) h η = fun j μ => P.w321324 h η j μ - θ := by
  funext j μ
  simp only [w189047.w321324]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem w661207 (P : w189047) (h η : ℝ) (θ : ℝ≥0) :
    w189047.w321324 (fun j k => min (P j k) θ) h η = fun j μ => min (P.w321324 h η j μ) θ := by
  funext j μ
  simp only [w189047.w321324]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem w819292 (P : w189047) (h η : ℝ) (θ : ℝ≥0) :
    w189047.w321324 (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.w321324 h η + fun j μ => min (P.w321324 h η j μ) θ) := by
  funext j μ
  simp only [w189047.w321324, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem w345579 {sc : w816080} (w857782 : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : w648824.v670591 sc i ≤ w648824.v670591 sc j := by
  unfold w648824.v670591
  apply Real.rpow_le_rpow_of_exponent_le w857782
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem w388231 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (w920300.w502244.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [w920300.w502244.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem w406833 {sc : w816080} (hT : w648824.w841544 sc) : w648824.v670591 sc 3 + w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have h13 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 3 := w345579 w857782 (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have w418287 : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    by_contra w262220
    have hlt : x < 2 := lt_of_not_ge w262220
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ w857782 (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := w418287.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have w574061 : w648824.v670591 sc 5 = x * w648824.v670591 sc 3 := by
    unfold w648824.v670591
    rw [hx, ← Real.rpow_add w404670]
    norm_num
  have h3 : 0 ≤ w648824.v670591 sc 3 := by unfold w648824.v670591; positivity
  rw [w574061]
  nlinarith

end w920300.w732021
