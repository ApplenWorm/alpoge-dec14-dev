import P.M93155

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem w602622 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem w096246 {y : F} (h2 : v 2 < 1) (hy : v y ≤ 1) (w376869 : v (y ^ 8 - 1) < 1) : v (y - 1) < 1 := by
  have hQ : v (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y - (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) ≤ 1 := by
    have hp : ∀ (n k : ℕ), v ((n : F) * y ^ k) ≤ 1 := fun n k => by
      rw [map_mul, map_pow]; exact mul_le_one' (w602622 v n) (pow_le_one₀ zero_le' hy)
    have e1 : (4 : F) * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y =
        ((4 : ℕ) : F) * y ^ 7 + ((28 : ℕ) : F) * y ^ 5 + ((28 : ℕ) : F) * y ^ 3 + ((4 : ℕ) : F) * y ^ 1 := by
      push_cast; ring
    have e2 : (14 : F) * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1 =
        ((14 : ℕ) : F) * y ^ 6 + ((35 : ℕ) : F) * y ^ 4 + ((14 : ℕ) : F) * y ^ 2 + ((1 : ℕ) : F) * y ^ 0 := by
      push_cast; ring
    rw [e1, e2]
    refine (v.map_sub _ _).trans (max_le ?_ ?_) <;>
      exact (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ((v.map_add _ _).trans
        (max_le (hp _ _) (hp _ _))) (hp _ _))) (hp _ _))
  have e : (y - 1) ^ 8 = (y ^ 8 - 1) - 2 * (4 * y ^ 7 + 28 * y ^ 5 + 28 * y ^ 3 + 4 * y -
      (14 * y ^ 6 + 35 * y ^ 4 + 14 * y ^ 2 + 1)) := by ring
  have h : v ((y - 1) ^ 8) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt w376869 ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ) h2
  have := w182369 v (M := 1) (by simpa using h)
  exact this

theorem w846252 {a : Fin 4 → F} (h2 : v 2 < 1) (w713276 : ∀ i, a i ≠ 0)
    (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w264725 : ∀ i, v (a i) = n746359 v a)
    (hbe : v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8) :
    v (a 2 / a 3 - 1) < 1 ∧ v (a 0 / a 3 - a 1 / a 3) < 1 := by
  have h3 : v (a 3) ≠ 0 := (Valuation.ne_zero_iff v).2 (w713276 3)
  have h1 : v (a 1) ≠ 0 := (Valuation.ne_zero_iff v).2 (w713276 1)
  have hn : n746359 v a ≠ 0 := w264725 3 ▸ h3
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  constructor
  · apply w096246 v h2
    · rw [map_div₀, w264725 2, w264725 3, div_self hn]
    · have : (a 2 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 3 ^ 8 := by
        rw [← e2]; field_simp [w713276 3]
      rw [this, map_div₀, map_pow, w264725 3]
      exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
  · have hr : v (a 0 / a 1 - 1) < 1 := by
      apply w096246 v h2
      · rw [map_div₀, w264725 0, w264725 1, div_self hn]
      · have : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp [w713276 1]
        rw [this, map_div₀, map_pow, w264725 1]
        exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).2 hbe
    have : a 0 / a 3 - a 1 / a 3 = (a 0 / a 1 - 1) * (a 1 / a 3) := by field_simp [w713276 1, w713276 3]
    rw [this, map_mul, map_div₀ v (a 1), w264725 1, w264725 3, div_self hn, mul_one]
    exact hr

end
end w439130.w208215
