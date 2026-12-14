module
public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w103271 (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc δ δ₁ o e Λ : ℝ} {q₁ q₂ q' : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ → 0 < q₂ →
    4 ^ w021946 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    ∃ w397086 q₁' R' : ℕ, 0 < w397086 ∧ 0 < q₁' ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ w397086 ∧ (w397086 : ℝ) * sc.T ^ 4 ≤ q' ∧
      4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁' ∧ (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ ∧ (q₂ : ℝ) ≤ q₁' ∧
      w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  refine ⟨c₀ + 22, by omega, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc δ δ₁ o e Λ q₁ q₂ q' hN hR hq₂ hq₁ hq'
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.w350050.1
  have w376869 : (8 : ℝ) ≤ 10 ^ 5000 :=
    calc (8 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w795835 : (8 : ℝ) ≤ sc.T := w376869.trans hT
  clear w376869 hT
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ := hN.w751549
  have hrN : (r : ℝ) ≤ w021946 β r := by
    have h1 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := hN.w496059
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hN1 : (1 : ℝ) ≤ w021946 β r := hr1.trans hrN
  have w650868 : 1 ≤ Θ := hN1.trans hR.w776342
  have w690640 : (w021946 β r : ℝ) ≤ sc.T :=
    hR.w776342.trans ((le_self_pow₀ w650868 (by omega)).trans hR.env.w412723)
  have w992766 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have w272506 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have hA1 : (1 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le w992766 w272506
  have w611601 : (q₂ : ℝ) * sc.T ^ 10 ≤ (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have w823201 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 by positivity)
    linarith
  have w863424 : (1 : ℝ) ≤ (4 : ℝ) ^ w021946 β r := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 := by
    have : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le w863424 this
    exact one_le_mul_of_one_le_of_one_le this w272506
  have w208363 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    have : (0 : ℝ) ≤ ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤
      (4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    linarith
  have hρ : ((w288658 β r : ℕ) : ℝ) ≤ 3 * sc.T := by
    simp only [w288658]; push_cast; linarith
  have w575008 : sc.T ^ (c₀ + 22) ≤ h := hR.env.w935568
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w575008
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have hG : h * sc.T ≤ sc.G :=
    (le_self_pow₀ w646872 (by omega)).trans hR.env.w919198
  have w093538 : (8 : ℝ) ≤ sc.G := by nlinarith
  refine ⟨⌈(q₂ : ℝ) * sc.T ^ 10⌉₊,
    ⌈(4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊,
    ⌈w841399 h * (w288658 β r : ℝ) * sc.G ^ 2 + 2⌉₊, ?_, ?_, w611601, ?_, ?_, ?_, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (by linarith)
  · have w911673 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have : sc.T ≤ sc.T ^ 6 := le_self_pow₀ w857782 (by norm_num)
      linarith
    have w428469 : (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 20 := by
      calc (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 6 * sc.T ^ 14 := by gcongr
        _ = sc.T ^ 20 := by ring
    calc ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) * sc.T ^ 4 ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) * sc.T ^ 4 := by
          gcongr
      _ = (q₂ : ℝ) * (2 * sc.T ^ 14) := by ring
      _ ≤ (q₂ : ℝ) * sc.T ^ 20 := by gcongr
      _ ≤ q' := hq'
  · exact_mod_cast Nat.le_ceil _
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) by positivity)
    have h2 : (4 : ℝ) * ((w021946 β r : ℝ) + 1) ≤ sc.T ^ 2 := by nlinarith
    have hPc : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc ((⌈(4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊ : ℕ) : ℝ) * sc.T ^ c₀
        ≤ (2 * ((4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))) * sc.T ^ c₀ := by gcongr; linarith
      _ ≤ (2 * ((4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 *
            (2 * ((q₂ : ℝ) * sc.T ^ 10)))) * sc.T ^ c₀ := by gcongr
      _ = (4 : ℝ) ^ w021946 β r * (4 * ((w021946 β r : ℝ) + 1)) * sc.T ^ (20 + c₀) * q₂ := by ring
      _ ≤ (4 : ℝ) ^ w021946 β r * sc.T ^ 2 * sc.T ^ (20 + c₀) * q₂ := by gcongr
      _ = (4 : ℝ) ^ w021946 β r * sc.T ^ (c₀ + 22) * q₂ := by ring
      _ ≤ q₁ := hq₁
  · have : (q₂ : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) w272506
    have := Nat.le_ceil ((4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 *
      (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))
    linarith
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w841399 h * (w288658 β r : ℝ) * sc.G ^ 2 + 2 by
      unfold w841399; positivity)
    have w659569 : w841399 h * (w288658 β r : ℝ) ≤ 5 * sc.G := by
      unfold w841399
      have h0 : (0 : ℝ) ≤ h := by linarith
      calc 7 / 5 * h * (w288658 β r : ℝ) ≤ 7 / 5 * h * (3 * sc.T) := by gcongr
        _ = 21 / 5 * (h * sc.T) := by ring
        _ ≤ 5 * sc.G := by nlinarith
    have w688451 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
    have h3 : w841399 h * (w288658 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc w841399 h * (w288658 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G * sc.G ^ 2 := by gcongr
        _ = 5 * sc.G ^ 3 := by ring
    have w626430 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 8 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := by gcongr
        _ = sc.G ^ 4 := by ring
    linarith

end w920300.v468098.w211720
