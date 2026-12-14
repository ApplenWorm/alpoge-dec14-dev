module

public import P.M93675

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w008961

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ}

private theorem w072717 {r : ℕ} (i : Fin r) : w920300.w047857.w687699 r i.castSucc = w920300.w047857.w687699 r i.succ + 1 := by
  simp only [w920300.w047857.w687699]
  rw [show ((i.castSucc : Fin (r + 1)) : ℕ) = (i : ℕ) from rfl,
    show ((i.succ : Fin (r + 1)) : ℕ) = (i : ℕ) + 1 from rfl]
  push_cast
  ring

private theorem w841406 {r : ℕ} {k : ℝ} (w532320 : 0 ≤ k) (i : Fin r) :
    ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.succ).toNNReal ≤ ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.castSucc).toNNReal := by
  apply Real.toNNReal_le_toNNReal
  rw [w072717]
  have : k * (w920300.w047857.w687699 r i.succ + 1) = k * w920300.w047857.w687699 r i.succ + k := by ring
  linarith

private theorem w713612 {r : ℕ} {k : ℝ} (w578897 : k ≤ 1) (i : Fin r) :
    ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.castSucc).toNNReal ≤ ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.succ).toNNReal + 1 := by
  rw [w072717]
  have e : k * (w920300.w047857.w687699 r i.succ + 1) = k * w920300.w047857.w687699 r i.succ + k := by ring
  calc ((r : ℝ) / 2 + k * (w920300.w047857.w687699 r i.succ + 1)).toNNReal
      ≤ ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.succ + 1).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    _ ≤ ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.succ).toNNReal + (1 : ℝ).toNNReal := Real.toNNReal_add_le
    _ = ((r : ℝ) / 2 + k * w920300.w047857.w687699 r i.succ).toNNReal + 1 := by rw [Real.toNNReal_one]

theorem w506635 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : w518834 p (a • w631223 r b c) := by
  intro i j μ _
  simp only [Pi.smul_apply, smul_eq_mul, w631223]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h' zero_le) le_rfl) zero_le

theorem w320067 (r : ℕ) (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ) (i : Fin r) (l : ℕ) (μ : ℝ) :
    (a • w631223 r b c) i.castSucc l μ ≤ (a • w631223 r b c) i.succ l μ + μ.toNNReal := by
  simp only [Pi.smul_apply, smul_eq_mul, w631223]
  have e : ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) =
      ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1 := by
    have : r - (i : ℕ) = r - ((i : ℕ) + 1) + 1 := by have := i.2; omega
    exact_mod_cast this
  rw [e]
  rcases hb01 l μ with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    have w916063 : a ≤ μ.toNNReal :=
      calc a = (a : ℝ).toNNReal := (Real.toNNReal_coe).symm
        _ ≤ μ.toNNReal := Real.toNNReal_le_toNNReal (hbs l μ (by rw [h1]; exact one_ne_zero))
    calc a * ((((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1) * 1 + c l μ)
        = a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + a := by ring
      _ ≤ a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + μ.toNNReal :=
        add_le_add le_rfl w916063

theorem w010839 (r : ℕ) {n : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 n b)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1) (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ) : w948984 p ((3 * a) • w604572 r a b c) := by
  have ha' : (0 : ℝ) < a := ha
  have hk : ∀ j μ, b j μ ≠ 0 → 0 ≤ 1 - 2 * μ / (3 * (a : ℝ)) ∧ 1 - 2 * μ / (3 * (a : ℝ)) ≤ 1 := by
    intro j μ w713276
    obtain ⟨h1, h2⟩ := hbs j μ w713276
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 2 * μ / (3 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
  have key : ∀ x y z w : ℝ≥0, 1 + x ≤ z → y ≤ w + 1 → x + y ≤ z + w := fun x y z w h1 h2 =>
    calc x + y ≤ x + (w + 1) := add_le_add le_rfl h2
      _ = (1 + x) + w := by ring
      _ ≤ z + w := add_le_add h1 le_rfl
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, w604572]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rcases hb01 j μ with h0 | h1
    · rw [h0, mul_zero, mul_zero]
    · rw [h1, mul_one, mul_one]
      exact w841406 (hk j μ (by rw [h1]; exact one_ne_zero)).1 i
  · simp only [Pi.smul_apply, smul_eq_mul, w604572]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases hb01 (j + 1) μ with h0 | h1
    · rw [h0, mul_zero, add_zero]
      exact (le_add_self.trans (hcb j μ)).trans le_self_add
    · have hbj : b j μ = 1 := by
        rcases hb01 j μ with h | h
        · have := hb.2.2.1 j μ
          rw [h1, h] at this
          exact absurd this (by norm_num)
        · exact h
      have hc' := hcb j μ
      rw [hbj] at hc'
      rw [h1, hbj, mul_one, mul_one]
      exact key _ _ _ _ hc' (w713612 (hk (j + 1) μ (by rw [h1]; exact one_ne_zero)).2 i)

theorem w874514 (n r : ℕ) : w192414 n (0 : w228079 r) :=
  fun _ => ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w778864 (r : ℕ) : w518834 p (0 : w228079 r) := fun _ _ _ _ => le_rfl

theorem w815863 [Fact p.Prime] (n : ℕ) {r : ℕ} (σ : w228079 r) : w362081 p n 0 σ = 0 := by
  simp [w362081, w183652, w883580.Cone.v376252, w883580.v036057, w025060]

end w920300.v493898.w008961

