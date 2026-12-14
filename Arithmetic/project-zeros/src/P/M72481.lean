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


private theorem w193757 {ϑ P d B : ℝ} (hP : 0 ≤ P) (w370961 : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd w370961).trans (by nlinarith)
private theorem w605483 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem w651663 {π P τ ϑ R m : ℝ} {N : ℕ} {x w972207 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ w545084 ξ : w560912 L.S} (hν : v234420 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (w370961 : 1 ≤ ϑ * P) (w586463 : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : w369767 E) (hi : Indep E Z)
    (hx : ∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ w032032 (w972207 i) R ∧ dist (w972207 i) (x i) ≤ τ) (n₀ : w521195 x₀)
    (f₀ : v050344 E x₀) (hz : ∀ i, v050344 Z (z i) ∧ w032032 (z i) R ∧ w225675 (z i) ≤ m) (hχ : w032032 χ R)
    (fin : L.w991640 χ ≠ ∞) (w954968 : ϑ * (L.w991640 χ).toReal ≤ 1)
    (w305471 : ∀ i, dist (L.w649606 (ν i) χ) (x i) ≤ 3) (w734719 : dist (L.w649606 c₀ χ) x₀ ≤ 3)
    (h₀ : L.v210510 ν ϑ z w545084) (r₀ : w032032 w545084 R)
    (w179931 : ∀ c, v050344 Z (L.w649606 c w545084)) (h : L.v210510 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ)
    (r : w032032 ξ (2 * R)) :
    dist (L.w649606 c₀ ξ) (x₀ ⊞₂ L.w649606 c₀ w545084) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have w823514 : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.v827238 L.w263693
  have w242663 : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (w603083 _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left w242663 hP]
  have nz : ∀ i, w225675 (z i) ≤ P := fun i => (((hz i).2.1.w847700 W.mass).1).trans w586463
  have hA : ∀ i, w225675 (w972207 i ⊞₂ z i) ≤ 2 * P := fun i => (w342624 _ _).trans <| by
    linarith [(((hx i).2.2.1.w847700 W.mass).1).trans w586463, nz i]
  have w561389 := w193757 hP₀.le w370961 ENNReal.toReal_nonneg w954968
  have d₀ := w193757 hP₀.le w370961 ENNReal.toReal_nonneg (v485862 h₀ w823514 nz).2
  have d := w193757 hP₀.le w370961 ENNReal.toReal_nonneg (v485862 h w823514 hA).2
  have w132534 : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.w991640 χ).toReal + (L.w991640 w545084).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul w132534 (add_le_add w561389 d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have w597550 : ∀ i, dist (w972207 i) (L.w649606 (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (w972207 i) (x i) (L.w649606 (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.w649606 (ν i) χ), w305471 i]
  have up := v834982 hν w823514 hR (by linarith) (fun i => (hz i).2.2) hχ fin w597550 h₀ r₀ w242663 hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, w645366, low⟩ := v746011 L hν hπ w823514 (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' w242663 <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul w132534 d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ w242663
  have w278090 : dist (χ ⊞₂ w545084) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ w545084), h.2 _ (w979470 hχ r₀ fin h₀.1).1, h₀.2 ζ w645366,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.w536773 c₀ ξ (χ ⊞₂ w545084)).trans_eq (dist_comm _ _)) 2
  have w775305 : ∀ {y u : W.M.F}, w521195 y → v050344 E y → v050344 Z u → w530770 u y = 0 := fun hy w971534 w338389 => by
    rw [w044525]
    simpa using (w986775 hi hy (fun p _ => (w468558 p).le) (by simpa using hy) w971534
      (w140289 E).1.zero (w140289 Z).1.zero w338389).2.1
  have b := w178286 hν hR hχ fin r₀ h₀.1 (w804525 h₀ w823514 fun i => (hz i).2.2) w305471 w734719
    (fun i => w775305 (hx i).1 (hx i).2.1 (w179931 _)) (w775305 n₀ f₀ (w179931 _)) hε'
  have c := w933315 (L.w649606 c₀ χ) (L.w649606 c₀ w545084) x₀ (L.w649606 c₀ w545084)
  rw [dist_self, add_zero] at c
  have w881442 := dist_triangle4 (L.w649606 c₀ ξ) (L.w649606 c₀ (χ ⊞₂ w545084)) (L.w649606 c₀ χ ⊞₂ L.w649606 c₀ w545084)
    (x₀ ⊞₂ L.w649606 c₀ w545084)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (w605483 hm (a.trans w278090)
    (b.trans (by linarith)))
end w357961.w080701.w565168
