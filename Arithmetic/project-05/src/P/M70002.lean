module

public import P.M02737

@[expose] public section

namespace w387988

private lemma w770481 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, w882629 M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, w882629 M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma w361953 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, w882629 M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : w882629 M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem w786217 : w045040 := by
  intro M₀ w140021
  have hM := w140021 M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := w770481 hM (x + y)
    obtain ⟨v, w573381, w961853⟩ := w770481 hM x
    obtain ⟨w, hw, hw0⟩ := w770481 hM y
    exact ⟨u, v, w, hu, w573381, hw, by rw [hu0, w961853, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, w573381, hw, h⟩
    rw [w361953 hM hu,
      w361953 hM w573381,
      w361953 hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end w387988
