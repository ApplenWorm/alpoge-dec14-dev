module
public import P.M34018
public import P.M21198

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w080701.w086414 Polynomial

theorem w783807 (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem w098147 (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem w602062 {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have w062960 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have w062960 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem w810975 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    ∃ i : ℕ, w203314 (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (w203314 (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        w203314 (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := w611715 h hD
  have w341762 : w555703 f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [w352805, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [w078253 a N h hD]
  simp_rw [w748946 hc w341762 i, w352805]
  have w051453 := w715205 hW N
  rw [h3] at w051453
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at w051453 ⊢
  push_cast
  simp only [w783807]
  have w190203 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize w698702 x (w555703 f₀ g₀) (w465446 x f₀ g₀) = o₁ at w051453 ⊢
  generalize w698702 y (w555703 f₀ g₀) (w465446 y f₀ g₀) = o₂ at w051453 ⊢
  generalize w698702 z (w555703 f₀ g₀) (w465446 z f₀ g₀) = w165681 at w051453 ⊢
  generalize w555703 f₀ g₀ = D at w051453 ⊢
  generalize (p : ℤ) ^ i = q at w190203 ⊢
  have hsN : o₁ + o₂ + w165681 ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + w165681 ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have w122372 := abs_nonneg ((a : ℤ) - q * w165681)
  have hqs := mul_le_mul_of_nonneg_left hs w190203
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + w165681 ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + w165681 ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' w190203
    nlinarith
  · have w862527 : (o₁ : ℤ) + o₂ + w165681 = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + w165681 = 2 * D + 1)
    have w221290 : q * ((o₁ : ℤ) + o₂ + w165681) = q * (2 * D + 1) := by rw [w862527]
    by_cases heq : o₁ = o₂ ∧ o₂ = w165681
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at w221290 ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with w713276 | w713276
      · have := w098147 (a : ℤ) w190203 w713276
        nlinarith
      · have := w098147 (a : ℤ) w190203 w713276
        nlinarith

theorem w046951 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (w964486 N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have w743982 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine w485857 N ω (c := 6) ?_
  intro E f g hfg
  have w772245 : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have w639603 : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg w743982.le w772245.le
  have w350689 : (w499190 p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := w912113 p ω E
  have w158765 : (p : ℝ) ^ E * ω < w499190 p ω E + 2 := w717484 p ω E
  generalize w499190 p ω E = a at w350689 w158765 ⊢
  by_cases hD : w555703 f g = 0
  · have h0 := w680902 a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have w918091 : w203314 (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (w203314 (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast w918091
    linarith
  obtain ⟨i, w417284, w688451⟩ := w810975 a hN hfg hD
  have hR1 : (w203314 (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast w417284
  rcases w688451 with h0 | ⟨o, ho, hlt⟩
  · have : (w203314 (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (w203314 (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 w772245.le
    linarith
  · rw [hi] at hR
    have w752278 := w602062 ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos w772245]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left w752278 w772245.le
    have h5 := mul_le_mul_of_nonneg_right hb2 w772245.le
    nlinarith
  · have w122121 : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω w772245.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) w122121
    nlinarith

end w920300.w651662
