module

public import P.M17872
public import P.M91135
public import P.M93821
public import P.M69977

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w611333

set_option maxHeartbeats 800000 in
theorem w953845 : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
    [Nonempty σ] {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : w566519) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ w111917 c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      v307400.w780015 c' sc g e (w858600 h η (w716736 A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.w514595 sc (Q α) (w858600 h η (w716736 A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl w776805 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH w556666 hSup w017495 hlo
    hU hUT w691000
  classical
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w236722 : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := w236722.trans w556666.w935568
  have w767044 : 0 < h := by linarith
  have w646872 : 1 ≤ h * sc.T := by nlinarith
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hΘ : Real.log sc.T ≤ Θ := w556666.w943696
  have w423507 : 0 ≤ Θ := w565757.trans hΘ
  have w972640 : (h * sc.T) ^ (c' + 1) ≤ sc.lo := w556666.w406919
  have w722820 : 1 ≤ sc.Y := ((one_le_pow₀ w646872).trans w972640).trans (w498222 sc)
  have w597482 : 0 < sc.Y := by linarith
  have w311977 : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (w972640.trans (w498222 sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg w646872
    push_cast at h1
    nlinarith [w556666.w767261]
  have w462571 : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 w311977
  have w515559 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 w556666.w848283
  have w351038 : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos w404670]
    exact Real.exp_le_exp.2 (by nlinarith)
  have w706548 : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log w404670).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have w376869 : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have w558830 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have w142431 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (w094685 α)
  have w251034 : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w565757
  have w675788 : Real.log Hn ≤ U := by
    have := hU α₀
    have := w142431 α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have w740289 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) w556666.w350050.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, w736681⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have w093057 : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have w119855 : 1 ≤ H := by rw [w736681]; linarith
  have w014067 : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [w736681]; nlinarith
  have w700731 : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) w014067
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow w404670]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, w730890⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ w646872
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le w119855 hp1
  have w400209 : H * (h * sc.T) ^ c' ≤ E := by rw [w730890]; exact Nat.le_ceil _
  have w238992 : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [w730890]
    linarith
  have w525367 : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (w014067.trans ?_) w462571 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left w351038 (by linarith)
    linarith
  obtain ⟨M, w357003⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have w239113 : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have w529011 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ w722820
  have w347809 : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w239113 w529011) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [w357003]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [w357003]
    linarith
  have w625586 : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) w515559 (by positivity)
        (by positivity)) w462571 (by positivity) (by positivity)
    linarith
  have w422788 : (1 : ℝ) ≤ E := hB1.trans w400209
  have w061906 : 1 ≤ E := by exact_mod_cast w422788
  have w216570 : (1 : ℝ) ≤ M := w347809.trans hM1
  have w487213 : 1 ≤ M := by exact_mod_cast w216570
  obtain ⟨F, w517647⟩ : ∃ F : σ → ℕ, F = fun α => if e.w907039 α then E else 1 := ⟨_, rfl⟩
  have w203289 : ∀ α, 1 ≤ F α := fun α => by rw [w517647]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [w517647]; dsimp only; split_ifs <;> omega
  have w067301 : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.w907039 (e.up π) := ⟨π, rfl⟩
    rw [w517647]; simp [hu]
  have w213430 : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.w907039 (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [w561867.up, w561867.lo] at h'
    rw [w517647]; simp [hn]
  have w651432 : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast w203289 α
  have w552095 : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, w880091⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have w894379 : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [w880091]; push_cast; ring
  have w252317 : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [w880091]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := w203289 α; omega)⟩
  have w083861 : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [w894379]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (w094685 α) (Nat.cast_nonneg M)) (w651432 α) zero_le_one
          (by positivity)
  have w332728 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [w083861 α]
  have w884515 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [w894379]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul w625586 ((w552095 α).trans w525367) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right w376869 h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [w094685 α])
        _ = _ := by ring
    have w190203 : (0 : ℝ) < q α := by linarith [w094685 α]
    have w081190 : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (w332728 α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos w190203 w081190).ne' (Real.exp_pos _).ne', Real.log_mul w190203.ne' w081190.ne',
          Real.log_exp]
  have w127002 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [w884515 α, hU α]
  have w328297 : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le w529011 hp1)
        linarith [w083861 α]
  have w899013 : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) w556666.w350050.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have w458178 : 0 < η := w556666.w890138
  have w103363 : η ≤ 1 / 50 := by
    have h1 := w556666.w551512
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg w423507, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) w899013
  have w675054 : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have w491383 : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have w704184 : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ ≤ η := w556666.w835297
  have w040200 : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left w704184 (Nat.cast_nonneg _)).trans w491383
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 w404670.le
      _ = sc.T := one_mul _
  have w461882 : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ w857782 (Nat.le_succ c')
  have w729828 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ w646872 (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) w461882
  subst w736681
  refine ⟨⟨h, η, k₁.toNat, w767044, w458178, w103363⟩, Q, w252317, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨w556666.w174030.trans hinv, w556666.w669941⟩, w040200, w675054.trans (by linarith), ?_, ?_, ?_, w556666.w537392, ?_,
      w556666.w272391⟩
    · exact (pow_le_pow_right₀ w857782 (Nat.le_succ c')).trans w556666.w935568
    · exact w729828.trans w556666.w406919
    · exact w729828.trans w556666.w659948
    · intro P hP
      obtain ⟨p1, p2⟩ := w556666.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact w729828.trans w556666.w919198
  ·
    have w679150 : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w420040) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le w239113 w529011)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.w206267, fun α => (w717041 (hH.ok α)).1,
      fun α => (w717041 (hH.ok α)).2, fun α => w005457 (hH.ok α) hH.w274595 _ rfl rfl rfl,
      fun α j μ w713276 => w286485 (hH.ok α) hH.w274595 _ rfl rfl w713276,
      w969750 e hH.w904357 hH.w349825 hH.w284285, ?_, ?_, ?_, ?_, ?_, w119855, w700731, w556666.w219237.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := w017495 α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [w094685 α])
    · intro α
      rw [w894379]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left w679150 (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (w651432 α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) w239113
      dsimp only
      linarith [w083861 α]
    · intro α
      linarith [w127002 α]
    · intro π
      dsimp only
      rw [w894379, w894379, w067301, w213430]
      have w329053 : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.w938749 π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le w691000 (by linarith [hH.w144903])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [w094685 (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul w400209 (mul_le_mul_of_nonneg_right w329053 (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (w328297 α), w127002 α, fun z hz => by linarith [w884515 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (w328297 α)) (by linarith [w127002 α])

end w920300.w502244.w767491
