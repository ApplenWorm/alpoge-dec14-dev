module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import P.M16961
public import P.M62477

@[expose] public section

noncomputable section

namespace w920300.v493898.w411873

structure w626514 (A a aQ c₀ : ℝ) (c w430135 w175595 : ℕ) (B C w056596 : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  w304326 : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  w332101 : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  w963530 : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  w859977 : x ^ (-(2 * A + 8)) ≤ 1 / 50
  w049471 : x ^ aQ ≤ (x ^ c₀) ^ 7
  w276691 : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  w104601 : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  w730150 : Real.log x ≤ x ^ c₀
  w632472 : C ≤ x
  w324921 : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  w158275 : x ^ a + 1 ≤ x ^ c
  w862646 : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max w056596 4) + 1) * n + Real.log x ^ 3
  w641148 : ∀ w325677 : ℝ, w325677 ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * w325677 + 80 * c₀ * Real.log x ≤ x ^ 2
  w858311 : ∀ w168457 : ℝ, w168457 ≤ B * Real.log x → 2 * w168457 + 100 * c₀ * Real.log x ≤ x ^ c₀
  w515110 : ∀ w325677 w168457 w864910 : ℝ, w325677 ≤ B * Real.log x → w168457 ≤ B * Real.log x → w864910 ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * w325677 + w175595 * (w168457 + (w430135 + 1) * w864910) ≤ x ^ 2

theorem w849280 (A a aQ w437575 C w056596 : ℝ) (d D : ℕ) (hA : 0 ≤ A) (w144644 : 0 ≤ w056596) :
    ∃ c₀ : ℝ, w437575 ≤ c₀ ∧ 0 < c₀ ∧ ∀ w430135 w175595 : ℕ, ∃ c : ℕ, w430135 ≤ c ∧ (w430135 + 1) * w175595 ≤ c ∧
      20 * (w430135 + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        w626514 A a aQ c₀ c w430135 w175595 B C w056596 d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real w920300.v493898.w411873.w550850 w920300.v493898.w411873.w027411
    w920300.v493898.w411873.w315416 in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max w437575 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right w437575 0
  have hm' := le_max_left w437575 0
  have w468052 := abs_nonneg aQ
  have w507598 := le_abs_self aQ
  have w139572 : 8 * A + 40 ≤ c₀ := by linarith
  have w645461 : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun w430135 w175595 => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = w430135 + (w430135 + 1) * w175595 + 20 * (w430135 + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have w502008 : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have w773225 : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, w502008, by omega, fun B => ?_⟩
  have w000881 : ∀ᶠ x : ℝ in atTop,
      w626514 A a aQ c₀ c w430135 w175595 B C w056596 d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max w056596 4) + 4),
      w486875 100 c₀ hc0, w486875 (D : ℝ) (c₀ - 3) (by linarith),
      w486875 (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      w486875 51 0.1 (by norm_num),
      w592247 1 c₀ hc0,
      w592247 (2 * |B| + 100 * c₀) c₀ hc0,
      w592247 (4 * |B|) 1 one_pos,
      w592247 (160 * c₀) 1 one_pos,
      w592247 (2 * ((w175595 : ℝ) * ((w430135 : ℝ) + 2)) * |B|) 1 one_pos,
      w944354 (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      w836122 1 3] with x hx hxC w755455 w715732 hD hcard w899229 w463900 w817782 w503436 w877254 w513829 w540136 w643367
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at w503436 w877254 w513829
    exact {
      two := hx2
      w304326 := w715732
      card := fun n K hn1 hn _ hK => v728609 A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      w332101 := w187293 A c₀ x hA w139572 hx
      w963530 := w597826 A x hA hx
      w859977 := w237188 A x hA hx
      w049471 := w401436 aQ c₀ x w645461 hx1
      w276691 := w745899 aQ c₀ x w645461 hx1
      w104601 := w544672 c₀ x D hx1 hD
      w730150 := by linarith
      w632472 := hxC
      w324921 := w585471 x hx1 w899229
      w158275 := w730953 a x c hx2 w773225
      w862646 := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => v343441 A c₀ w056596 x lq n hA hc0.le hx1 hn1 hn hlq w540136 w643367 w755455
      w641148 := fun w325677 w396579 k hk => w367014 B c₀ x w325677 k hx2 w396579 hk w503436 w877254
      w858311 := fun w168457 hlh => w042350 B c₀ x w168457 hx1 hlh w817782
      w515110 := fun w325677 w168457 w864910 w396579 hlh w180663 k hk =>
        w723314 B x w325677 w168457 w864910 w430135 w175595 k hx2 w396579 hlh w180663 hk w503436 w513829 }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp w000881
  exact ⟨x₁, hx₁⟩

end w920300.v493898.w411873
