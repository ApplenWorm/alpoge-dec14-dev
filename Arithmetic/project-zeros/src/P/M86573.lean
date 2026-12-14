module
public import P.M91130
public import P.M69944
public import P.M48164
public import P.M82399
public import P.M07945
public import P.M14048
public import P.M60266
public import P.M22007
public import P.M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w187325

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216 w920300.v599355 w920300.w047857

theorem w402183 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, w883580.w081091 sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.w514595 sc q (a φ),
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : v617641, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : w536022 κ m => 2 ^ e) v 0 (v173046.w782227 (Q := fun _ : w536022 κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (w964453 h : ℝ)) (w648824.v670591 sc 5) := by
  refine ⟨0, fun ce _ w779472 => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS e q _ he1 w441559 hq hlq a ha J₀ 𝓔 w800729 hN v w573381
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w671688 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w192644 : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ w650868 hc).trans hS.w817031
    have hr := Real.rpow_le_rpow (by positivity) w192644 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.w937904
  have hκ : (κ : ℝ) ≤ Θ := hS.w592938
  have w920957 : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases w573381 with w573381 | w573381 | w573381 <;> rw [w573381] at hu <;> simp at hu <;> subst hu <;> norm_num
  have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [w364621]
    | some _ => simp [w364621]; norm_num
  have hρ : ((w364621 v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.w076532]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.w076532]
      linarith [hS.w076532]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith [sc.w581903]
  have w767044 : 0 < h := hS.hh
  have w646872 : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.w487912])
    have h2 : sc.T ^ c ≤ h := hS.w370779.w712866
    nlinarith [sc.w487912]
  have w450578 : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ w646872 (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.w370779.w406919
    have h3 : sc.lo ≤ sc.Y := sc.w498222
    nlinarith [sc.w487912]
  have w625366 : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.w098468
  have w462571 : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have w748215 : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ w722820 (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact w450578.trans w748215
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := w625366
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.w370779.w849148
  have hQ' : ∀ α : w536022 κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : w536022 κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ w462571 (by positivity) sc.w282656.le
  have w463900 : ∀ α : w536022 κ m, Real.log (((fun _ : w536022 κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : w536022 κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg w404670.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.w076532]
      linarith
    linarith
  have hE := v173046.w341179 (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.w350050 v w920957 0 (w364621 v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' w463900 hnm
  refine w920300.v468098.w963775.w186290 hE ?_
  have hϖ : (0 : ℝ) < (w964453 h : ℝ) := by
    simp only [w964453, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have w169478 : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.w219194]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (w964453 h : ℝ) * sc.G ^ 2 ≤ (⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(w964453 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end w920300.Base.w187325
