import P.M95527

section

noncomputable section
namespace w439130
open v896959

def w872128 (w949398 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ w949398 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → v285448 (ι × Fin d) (κ × Fin d) Unit n s (w949398 k) J₀ Q →
    w763284 d ι κ n s k J₀ ((Q + 1) * w949398 k)

theorem w875755 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (v574918 r) ≤ w500368 d r s l m κ ∧ 7 ≤ w500368 d r s l m κ ∧ d + 1 ≤ w500368 d r s l m κ ∧ m + 1 ≤
        w500368 d r s l m κ := by
  have h1 : m + 1 ≤ w355979 m * (l + s + 1) + w354531 d κ (d + 1) := by
    have : m + 1 ≤ w355979 m := by unfold w355979; nlinarith
    nlinarith [Nat.zero_le (w354531 d κ (d + 1)), Nat.zero_le (w355979 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (v574918 r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = w355979 m * (l + s + 1) + w354531 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [w500368, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have w911673 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have w376869 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have w004267 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem w619629 (d t : ℕ) : 2 ≤ w807948 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold w807948
  nlinarith

theorem w293640 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ w351061.w647290 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)

theorem w622566 (ε A : ℝ) : w351061.w588642 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end w439130
