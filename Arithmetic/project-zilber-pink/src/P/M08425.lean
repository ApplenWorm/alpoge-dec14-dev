module

public import P.M14040
import P.M72481

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w326873 w032032 v234420 w840213)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (w109547)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253.w357961.w080701.w565168
export _root_.w357961.w080701.w565168 (w677320 w651663)
end w357961.w534253.w357961.w080701.w565168
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466

variable {K : Type} [Field K] [Infinite K] {W : w058570 K}

theorem w419729 (L : w326873 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ}
    (w370961 : 0 ≤ ϑ) (g : w328301) {z z' : ι → W.M.F} {ξ w005195 : w560912 L.S} (h : L.v210510 ν ϑ z ξ)
    (h' : L.v210510 ν ϑ z' w005195) {δ : ℝ} (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, v234420 ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, w032032 (z i) R) (c : K) :
    dist (g • L.w649606 c ξ) (L.w649606 c w005195) ≤ δ := by
  obtain ⟨π, R, hν, w823514, hR, w960712, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, uniq⟩ := w565168.w677320 L g
  obtain ⟨ζ, hζ, -⟩ := L.v413367 hν w823514 hR w960712 (fun i => g • z i)
    fun i => (w840213 g (δ := 0)).1 (hz i)
  rw [← ev, ← uniq ν ϑ z ξ ζ w370961 h hζ]
  exact (L.w536773 c _ _).trans <| (hζ.w994276 h').trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => hd i

theorem w270109 (L : w326873 W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ : ℝ} (w370961 : 0 ≤ ϑ) {Z : w131897 → Γ} {z : ι → W.M.F} (hz : ∀ i, v050344 Z (z i)) {ξ : w560912 L.S}
    (h : L.v210510 ν ϑ z ξ) (c : K) : v050344 Z (L.w649606 c ξ) := by
  intro g hg
  obtain ⟨Ψ, ev, -, -, uniq⟩ := w565168.w677320 L g
  have e : (fun i => g • z i) = z := funext fun i => hz i g hg
  rw [← ev, ← uniq ν ϑ z ξ ξ w370961 h (by rwa [e])]

private theorem w050744 (c : ℕ) : ∀ᶠ s : Sc in v620471, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.w109547 (c + 1) ^ 2 ∧
    16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.w109547 (c + 1) ^ 2 := by
  filter_upwards [w194841 20, w687751 64 (14 * c + 6)] with s hl w513829
  have w308160 : 0 < s.lam := by linarith
  have hN := Nat.ceil_lt_add_one (by positivity : 0 ≤ s.lam ^ (4 * c + 2))
  have w632629 : 0 < s.J := lt_of_lt_of_le (by positivity) w513829
  refine ⟨hl, w632629, ⌈s.lam ^ (4 * c + 2)⌉₊,
    Nat.ceil_pos.2 (by positivity), ?_, ?_⟩ <;> rw [Sc.w109547, inv_pow] <;> field_simp
  · rw [show (s.lam ^ c) ^ 2 * (s.lam ^ (c + 1)) ^ 2 = s.lam ^ (4 * c + 2) by ring]
    exact Nat.le_ceil _
  calc _ ≤ 16 * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 * (s.lam ^ (c + 1)) ^ 2 := by
        gcongr; linarith [one_le_pow₀ (n := 4 * c + 2) (by linarith : 1 ≤ s.lam)]
    _ = 64 * s.lam ^ (14 * c + 6) := by ring
    _ ≤ s.J := w513829

theorem split (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ {K : Type} [Field K] [Infinite K] (W : w058570 K)
    [W.IsDense] (L : w326873 W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ]
    (ν : ι → K) (ϑ R m : ℝ) (E : w131897 → Γ) (Z : w131897 → Δ) (x w972207 z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K)
    (χ w545084 ξ : w560912 L.S),
    v234420 ν s.J⁻¹ → s.w109547 c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → w369767 E → Indep E Z →
    (∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ w032032 (w972207 i) R ∧ dist (w972207 i) (x i) ≤ s.w109547 (c + 1)) →
    w521195 x₀ → v050344 E x₀ → (∀ i, v050344 Z (z i) ∧ w032032 (z i) R ∧ w225675 (z i) ≤ m) →
    w032032 χ R → L.w991640 χ ≠ ∞ → ϑ * (L.w991640 χ).toReal ≤ 1 →
    (∀ i, dist (L.w649606 (ν i) χ) (x i) ≤ 3) → dist (L.w649606 c₀ χ) x₀ ≤ 3 →
    L.v210510 ν ϑ z w545084 → w032032 w545084 R → L.v210510 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ → w032032 ξ (2 * R) →
    dist (L.w649606 c₀ ξ) (x₀ ⊞₂ L.w649606 c₀ w545084) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [w050744 c] with s ⟨hl, w513829, N, hN, hκ, hε⟩
  intro K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x w972207 z x₀ c₀ χ w545084 ξ hν w370961 hR hm hE hi hx n₀ f₀ hz hχ fin
    w954968 w305471 w734719 h₀ r₀ h r
  have w308160 : 0 < s.lam := by linarith
  have one : s.w109547 c * s.lam ^ c = 1 := by rw [Sc.w109547, ← mul_pow, inv_mul_cancel₀ w308160.ne', one_pow]
  refine w565168.w651663 hν (inv_nonneg.2 w513829.le) (one_le_pow₀ (by linarith))
    (one.symm.le.trans (mul_le_mul_of_nonneg_right w370961 (pow_nonneg w308160.le c))) hR ?_ hN hκ hε hE hi
    hx n₀ f₀ hz hχ fin w954968 w305471 w734719 h₀ r₀
    (w270109 L ((pow_nonneg (inv_nonneg.2 w308160.le) c).trans w370961) (fun i => (hz i).1) h₀) h r
  rw [Sc.w109547, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ w308160.ne', one_pow, one_mul, one_div]
  exact inv_anti₀ (by norm_num) hl

end w357961.w534253.w357961.w080701
