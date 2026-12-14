import Mathlib
import P.M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w047935

open MvPowerSeries w733392.w556726.Z

noncomputable section

variable {m : ℕ}

theorem w344183 (w : Fin m → ℕ) (μ : Fin m →₀ ℕ) : Finsupp.weight w μ = ∑ j, μ j * w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

def w459961 (w : Fin m → ℕ) (n : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    rw [map_add, ha μ hμ, hb μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    intro s f hf μ hμ
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add] at hp'
    rw [hf p.2 (by omega), mul_zero]

theorem w791186 {w : Fin m → ℕ} {n : ℕ} {f : MvPowerSeries (Fin m) ℂ} :
    f ∈ w459961 w n ↔ ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0 := Iff.rfl

theorem w249438 (w : Fin m → ℕ) (a b : ℕ) : w459961 w a * w459961 w b ≤ w459961 w (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg μ hμ
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
  rw [map_add] at hp'
  by_cases h1 : Finsupp.weight w p.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem w643015 (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) : w542968 m ≤ w459961 w 1 := by
  intro f hf μ hμ
  have h0 : μ = 0 := by
    ext j
    by_contra hj
    rw [w344183] at hμ
    have h1 : μ j * w j ≤ ∑ i, μ i * w i :=
      Finset.single_le_sum (f := fun i => μ i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : 1 ≤ μ j * w j := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hj) (hw j)
    simp at hj
    omega
  rw [h0, coeff_zero_eq_constantCoeff_apply]
  exact hf

theorem w943131 (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) (n : ℕ) : w542968 m ^ n ≤ w459961 w n := by
  induction n with
  | zero =>
    intro f _ μ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (w643015 w hw)).trans (w249438 w n 1)

open Classical in
def v804236 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) : MvPowerSeries (Fin m) ℂ :=
  fun ν => if (∀ i : Fin m, i < j → ν i = 0) then coeff (ν + Finsupp.single j 1) f else 0

theorem w893956 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) (μ : Fin m →₀ ℕ) :
    coeff μ (X j * v804236 f j) =
      if 1 ≤ μ j ∧ ∀ i : Fin m, i < j → μ i = 0 then coeff μ f else 0 := by
  classical
  rw [show (X j : MvPowerSeries (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases h1 : 1 ≤ μ j
  · rw [if_pos (Finsupp.single_le_iff.mpr h1), one_mul]
    have hsub : ∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = μ i := by
      intro i hi
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hi).symm, Nat.sub_zero]
    have w081924 : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    show (if (∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) then
        coeff (μ - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = _
    rw [w081924]
    by_cases h2 : ∀ i : Fin m, i < j → μ i = 0
    · rw [if_pos (fun i hi => (hsub i hi).trans (h2 i hi)), if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.mp h)), if_neg (fun h => h1 h.1)]

theorem w546601 (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0) :
    f = ∑ j, X j * v804236 f j := by
  classical
  ext μ
  rw [map_sum]
  simp_rw [w893956]
  by_cases hμ : μ = 0
  · subst hμ
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  · have w713276 : (Finset.univ.filter fun j : Fin m => μ j ≠ 0).Nonempty := by
      by_contra h
      apply hμ
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set w271445 := (Finset.univ.filter fun j : Fin m => μ j ≠ 0).min' w713276 with hj0
    have w304019 : μ w271445 ≠ 0 := by
      have := Finset.min'_mem _ w713276
      rw [← hj0] at this
      simpa using this
    have w159613 : ∀ i : Fin m, μ i ≠ 0 → w271445 ≤ i := fun i hi =>
      Finset.min'_le _ i (by simpa using hi)
    rw [Finset.sum_eq_single w271445]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr w304019, fun i hi => by
        by_contra h; exact absurd (w159613 i h) (not_le.mpr hi)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (w159613 j (by omega)) (not_le.mpr h)
      · exact w304019 (h2 w271445 h)
    · intro h
      exact absurd (Finset.mem_univ w271445) h

theorem w404200 (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0)
    (h1 : ∀ k, coeff (Finsupp.single k 1) f = 0) : f ∈ w542968 m ^ 2 := by
  rw [w546601 f h0, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · show X j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  · show v804236 f j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply]
    show (if (∀ i : Fin m, i < j → (0 : Fin m →₀ ℕ) i = 0) then
        coeff (0 + Finsupp.single j 1) f else 0) = 0
    rw [zero_add]
    simp [h1]

theorem w148142 {P : Type} [CommRing P] [Algebra ℂ P] (Φ : P →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ (c : ℂ) (q : P), Φ (c • q) = c • Φ q) (E : ℕ → Submodule ℂ P)
    (w400209 : (1 : P) ∈ E 0) (w568634 : Monotone E)
    (w586625 : ∀ (a b : ℕ) (x y : P), x ∈ E a → y ∈ E b → x * y ∈ E (a + b))
    {ι : Type} (s : Finset ι) (ℓ : ι → P) (w021025 : ∀ i ∈ s, ℓ i ∈ E 2)
    (w364097 : ∀ i ∈ s, Φ (ℓ i) ∈ w542968 m)
    (w477261 : ∀ r ∈ w542968 m, ∃ c : ι → ℂ, r - ∑ i ∈ s, c i • Φ (ℓ i) ∈ w542968 m ^ 2) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ E (2 * n), f - Φ q ∈ w542968 m ^ n := by
  have hD : ∀ (k : ℕ) (g : MvPowerSeries (Fin m) ℂ), g ∈ w542968 m ^ k →
      ∃ q ∈ E (2 * k), Φ q ∈ w542968 m ^ k ∧ g - Φ q ∈ w542968 m ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g _
      refine ⟨constantCoeff g • (1 : P), Submodule.smul_mem _ _ w400209, by simp, ?_⟩
      rw [hΦ, map_one, zero_add, pow_one]
      show _ ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, map_sub, smul_eq_C_mul, mul_one, constantCoeff_C, sub_self]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro g1 hg1 r hr
        obtain ⟨w087246, w064054, w295154, w094685⟩ := ih g1 hg1
        obtain ⟨c, hc⟩ := w477261 r hr
        set l' : P := ∑ i ∈ s, c i • ℓ i with hl'
        have w594049 : l' ∈ E 2 := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (w021025 i hi)
        have w317736 : Φ l' = ∑ i ∈ s, c i • Φ (ℓ i) := by
          rw [hl', map_sum]
          exact Finset.sum_congr rfl fun i _ => hΦ _ _
        have w496552 : Φ l' ∈ w542968 m := by
          rw [w317736]
          exact Ideal.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (w364097 i hi)
        refine ⟨w087246 * l', ?_, ?_, ?_⟩
        · have := w586625 _ _ _ _ w064054 w594049
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at this
        · rw [map_mul, pow_succ]
          exact Ideal.mul_mem_mul w295154 w496552
        · rw [map_mul, show g1 * r - Φ w087246 * Φ l' = (g1 - Φ w087246) * r + Φ w087246 * (r - Φ l') by ring]
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul w094685 hr
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul w295154 (by rw [w317736]; exact hc)
      · rintro x y ⟨qx, w004342, w664955, w255491⟩ ⟨w115766, w930993, w213272, w566506⟩
        refine ⟨qx + w115766, Submodule.add_mem _ w004342 w930993, by rw [map_add]; exact Ideal.add_mem _ w664955 w213272, ?_⟩
        rw [map_add, show x + y - (Φ qx + Φ w115766) = (x - Φ qx) + (y - Φ w115766) by ring]
        exact Ideal.add_mem _ w255491 w566506
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨q, w880555, hq⟩ := ih f
    obtain ⟨q', w565499, _, hq'⟩ := hD n _ hq
    refine ⟨q + q', w568634 (by omega) (Submodule.add_mem _ w880555 w565499), ?_⟩
    rw [map_add, show f - (Φ q + Φ q') = f - Φ q - Φ q' by ring]
    exact hq'

theorem w792395 (b : ℕ) : ∀ k : ℕ, (b + 1) ^ k ≤ b ^ k + k * (b + 1) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := w792395 b k
    have hb : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ b) k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      calc (b + 1) ^ (k + 1 + 1) = (b + 1) ^ (k + 1) * (b + 1) := pow_succ _ _
        _ ≤ (b ^ (k + 1) + (k + 1) * (b + 1) ^ k) * (b + 1) := Nat.mul_le_mul_right _ ih
        _ = b ^ (k + 1 + 1) + b ^ (k + 1) + (k + 1) * (b + 1) ^ (k + 1) := by ring
        _ ≤ b ^ (k + 1 + 1) + (k + 1 + 1) * (b + 1) ^ (k + 1) := by
          have h2 : b ^ (k + 1) ≤ (b + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
          nlinarith [h2]

theorem w773169 (X A C m : ℕ) (hC : 1 ≤ C) (h : ∀ k, 1 ≤ k → X * k ^ m ≤ (A * k + C) ^ m) :
    X ≤ A ^ m := by
  have h2 : ∀ n, 1 ≤ n → X * n ^ m ≤ (A * n + 1) ^ m := by
    intro n hn
    have := h (C * n) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    rw [show A * (C * n) + C = C * (A * n + 1) by ring, mul_pow, mul_pow,
      show X * (C ^ m * n ^ m) = C ^ m * (X * n ^ m) by ring] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))
  rcases m with _ | m
  · simpa using h2 1 le_rfl
  by_contra hX
  push Not at hX
  set n := (m + 1) * (A + 1) ^ m + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have e1 := h2 n hn1
  have e2 := w792395 (A * n) (m + 1)
  simp only [Nat.add_sub_cancel] at e2
  have w694113 : (A * n + 1) ^ m ≤ ((A + 1) * n) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have w033666 : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ X * n ^ (m + 1) := Nat.mul_le_mul_right _ hX
  have w574061 : n ^ (m + 1) ≤ (m + 1) * (A + 1) ^ m * n ^ m := by
    have : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by
      calc (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ (A * n + 1) ^ (m + 1) := w033666.trans e1
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * (A * n + 1) ^ m := e2
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ w694113) _
        _ = A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by rw [mul_pow]
    rw [mul_pow] at this
    nlinarith
  have w727708 : n ≤ (m + 1) * (A + 1) ^ m := by
    rw [pow_succ, mul_comm (n ^ m) n] at w574061
    exact Nat.le_of_mul_le_mul_right w574061 (Nat.pow_pos hn1)
  omega

end

end w733392.w556726.w047935
