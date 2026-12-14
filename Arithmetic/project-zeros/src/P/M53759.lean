module

public import P.M86723
public import P.M70417
public import P.M53435
public import P.M10748
public import P.M75418

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem w179321 (sh : G → ℕ → ℝ) (w800729 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |w169000 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (w717807 : l < L) (w512847 : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (w744766 : ∀ τ, w425501 η' (F τ))
    (w513829 : ∀ τ, w812168 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (w773064 : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (w702786 : ∀ τ, w425501 η' (P τ)) :
    w417772 sh K₀ l F + w917169 l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      w438198 sh K₀ Z (2 * L) (F + P) (F + P) := by
  have w262360 : 0 < L := lt_of_le_of_lt hl w717807
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w172889 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], w773064 τ u⟩
  rw [w983446.w504315 sh K₀ Z (2 * L) hη F P F P w744766 w702786 w744766 w702786 w172889 hPb w172889 hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans w512847
  have w653367 := w983446.w026347 sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs w744766
  have w190408 := w983446.w574006 sh w800729 K₀ C hC hη hl w717807 w512847 F P hF0 hFn hFs w744766 w513829 hP0 w773064 hPs
    w702786
  have w887421 := w983446.w584253 sh K₀ Z (2 * L) w717807.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have w717890 := w983446.w252067 sh w800729 K₀ Z (2 * L) (by linarith) P hP0
  rw [w653367, w887421]
  linarith

theorem w505031 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    w438198 sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * w793670 p c Z U f := by
  simp only [w438198, w793670, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end w920300
