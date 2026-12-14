module

public import P.M37473
import P.M72481

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

variable {K : Type} [Field K] [Infinite K] {W : w058570 K}

theorem w419729 (L : w326873 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (w370961 : 0 ≤ ϑ)
    (g : w328301) {z z' : ι → W.M.F} {ξ w005195 : w560912 L.S} (h : L.v210510 ν ϑ z ξ) (h' : L.v210510 ν ϑ z' w005195) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, v234420 ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, w032032 (z i) R) (c : K) :
    dist (g • L.w649606 c ξ) (L.w649606 c w005195) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := w565168.w677320 L g
  obtain ⟨ζ, hζ, -⟩ := L.v413367 hν pos hR hπ (fun i => g • z i) fun i => (w840213 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ w370961 h hζ]
  exact (L.w536773 c ζ w005195).trans ((hζ.w994276 h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem w270109 (L : w326873 W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (w370961 : 0 ≤ ϑ)
    {Z : w131897 → Γ} {z : ι → W.M.F} (hz : ∀ i, v050344 Z (z i)) {ξ : w560912 L.S} (h : L.v210510 ν ϑ z ξ) (c : K) :
    v050344 Z (L.w649606 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := w565168.w677320 L g
  rw [← ev, ← push ν ϑ z ξ ξ w370961 h (by simpa only [hz _ g hg] using h)]

private theorem w050744 (c : ℕ) : ∀ᶠ s : Sc in v620471, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.w109547 (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.w109547 (c + 1) ^ 2 := by
  filter_upwards [w194841 20, w163605 1, w687751 64 (14 * c + 6)] with s hl hJ₁ w513829
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.w109547, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.w109547 (c + 1) ^ 2 := by rw [Sc.w109547, inv_pow]; field_simp; ring

theorem split (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ {K : Type} [Field K] [Infinite K] (W : w058570 K) [W.IsDense]
    (L : w326873 W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : w131897 → Γ) (Z : w131897 → Δ) (x w972207 z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ w545084 ξ : w560912 L.S),
    v234420 ν s.J⁻¹ → s.w109547 c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → w369767 E → Indep E Z →
    (∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ w032032 (w972207 i) R ∧ dist (w972207 i) (x i) ≤ s.w109547 (c + 1)) → w521195 x₀ → v050344 E x₀ →
    (∀ i, v050344 Z (z i) ∧ w032032 (z i) R ∧ w225675 (z i) ≤ m) →
    w032032 χ R → L.w991640 χ ≠ ∞ → ϑ * (L.w991640 χ).toReal ≤ 1 →
    (∀ i, dist (L.w649606 (ν i) χ) (x i) ≤ 3) → dist (L.w649606 c₀ χ) x₀ ≤ 3 →
    L.v210510 ν ϑ z w545084 → w032032 w545084 R → L.v210510 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ → w032032 ξ (2 * R) →
    dist (L.w649606 c₀ ξ) (x₀ ⊞₂ L.w649606 c₀ w545084) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [w050744 c] with s ⟨hl, w513829, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x w972207 z x₀ c₀ χ w545084 ξ
    hν w370961 hR _ hE hi hx n₀ f₀ hz hχ fin w954968 w305471 w734719 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have w823514 : 0 ≤ ϑ := le_trans (by unfold Sc.w109547; positivity) w370961
  have w152148 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right w370961 (by positivity))
    rw [Sc.w109547, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.w109547 (c + 1) ≤ 1 / 20 := by
    rw [Sc.w109547, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact w565168.w651663 hν (by positivity) (one_le_pow₀ (by linarith)) w152148 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin w954968
    w305471 w734719 h₀ r₀ (w270109 L w823514 (fun i => (hz i).1) h₀) h r

end w357961.w080701
