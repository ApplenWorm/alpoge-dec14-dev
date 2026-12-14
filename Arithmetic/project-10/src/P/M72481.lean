module

public import P.M62856

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

variable {K : Type} [Field K] [Infinite K] {W : w058570 K} [W.IsDense] {L : w326873 W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : w131897 → Γ} {Z : w131897 → Δ}

private theorem w193757 {ϑ P d B : ℝ} (hP : 0 ≤ P) (w370961 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right w370961 hd]

private theorem w605483 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem w651663 {π P τ ϑ R m : ℝ} {N : ℕ} {x w972207 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ w545084 ξ : w560912 L.S}
    (hν : v234420 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (w370961 : 1 ≤ ϑ * P) (w586463 : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : w369767 E) (hi : Indep E Z)
    (hx : ∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ w032032 (w972207 i) R ∧ dist (w972207 i) (x i) ≤ τ) (n₀ : w521195 x₀) (f₀ : v050344 E x₀)
    (hz : ∀ i, v050344 Z (z i) ∧ w032032 (z i) R ∧ w225675 (z i) ≤ m) (hχ : w032032 χ R) (fin : L.w991640 χ ≠ ∞)
    (w954968 : ϑ * (L.w991640 χ).toReal ≤ 1) (w305471 : ∀ i, dist (L.w649606 (ν i) χ) (x i) ≤ 3) (w734719 : dist (L.w649606 c₀ χ) x₀ ≤ 3)
    (h₀ : L.v210510 ν ϑ z w545084) (r₀ : w032032 w545084 R) (w179931 : ∀ c, v050344 Z (L.w649606 c w545084))
    (h : L.v210510 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ) (r : w032032 ξ (2 * R)) :
    dist (L.w649606 c₀ ξ) (x₀ ⊞₂ L.w649606 c₀ w545084) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have w823514 : 0 ≤ ϑ := by nlinarith
  have w242663 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (w603083 _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w880167 : ∀ i, w225675 (z i) ≤ P := fun i => ((hz i).2.1.w847700 W.mass).1.trans w586463
  have hR : 0 ≤ R := (w603083 _).trans ((hz i₀).2.1.w847700 W.mass).1
  have w801006 : ∀ i, w225675 (w972207 i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [w342624 (w972207 i) (z i), ((hx i).2.2.1.w847700 W.mass).1, w880167 i]
  have w561389 := w193757 hP₀ w370961 ENNReal.toReal_nonneg w954968
  have d₀ := w193757 hP₀ w370961 ENNReal.toReal_nonneg (v485862 h₀ w823514 w880167).2
  have d := w193757 hP₀ w370961 ENNReal.toReal_nonneg (v485862 h w823514 w801006).2
  have drop : 2 * (π * (2 * R * ((L.w991640 χ).toReal + (L.w991640 w545084).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := v834982 (β := 7 / 2) hν w823514 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := w972207) (fun i => by
    linarith [dist_triangle_right (w972207 i) (L.w649606 (ν i) χ) (x i), (hx i).2.2.2, w305471 i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, w645366, low⟩ := v746011 L (κ := 3 * τ) (ε := τ) hν hπ w823514 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) w801006 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) w242663 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ w545084) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (w979470 hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ w645366
    nlinarith [sq_nonneg (dist ζ w545084)]
  have fib := w178286 hν hR hχ fin r₀ h₀.1 (w804525 h₀ w823514 fun i => (hz i).2.2) w305471 w734719
    (fun i => (w044525 _ _).trans (w145035 hi (hx i).1 (hx i).2.1 (w179931 _)))
    ((w044525 _ _).trans (w145035 hi n₀ f₀ (w179931 _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (w605483 hm close (fib.trans (by linarith)))
  have last : dist (L.w649606 c₀ χ ⊞₂ L.w649606 c₀ w545084) (x₀ ⊞₂ L.w649606 c₀ w545084) ≤ 3 :=
    (w933315 _ _ _ _).trans (by simpa using w734719)
  linarith [dist_triangle4 (L.w649606 c₀ ξ) (L.w649606 c₀ (χ ⊞₂ w545084)) (L.w649606 c₀ χ ⊞₂ L.w649606 c₀ w545084) (x₀ ⊞₂ L.w649606 c₀ w545084),
    L.w536773 c₀ ξ (χ ⊞₂ w545084), dist_comm ξ (χ ⊞₂ w545084)]

end w357961.w080701.w565168
