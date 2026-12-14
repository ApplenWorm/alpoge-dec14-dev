module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.Field.v690086.w065411

theorem w003948 (f : ℤ → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) (n : ℕ) (a : ℤ) :
    |∑ k ∈ Finset.range n, f (k + a) - ∑ k ∈ Finset.range n, f (k + (a + 1))| ≤ 2 * C := by
  have h : ∑ k ∈ Finset.range n, f (k + (a + 1)) - ∑ k ∈ Finset.range n, f (k + a) =
      f (n + a) - f a := by
    rw [← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun k : ℕ => f ((k : ℤ) + a)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [show (k : ℤ) + 1 + a = k + (a + 1) by ring]
  rw [abs_sub_comm, h]
  have h1 := abs_le.1 (hf (n + a))
  have h2 := abs_le.1 (hf a)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem w473005 (n : ℕ) {C : ℝ} (s : ℤ) :
    ∀ f : ℤ → ℝ, (∀ x, |f x| ≤ C) →
      |∑ k ∈ Finset.range n, f k - ∑ k ∈ Finset.range n, f (k + s)| ≤ 2 * C * |(s : ℝ)| := by
  refine Int.induction_on s ?_ ?_ ?_
  · intro f _
    simp
  · intro m ih f hf
    have h1 := ih f hf
    have h2 := w003948 f hf n m
    have hm1 : |(((m : ℤ) + 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    have hm0 : |((m : ℤ) : ℝ)| = (m : ℝ) := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [hm1]
    rw [hm0] at h1
    calc _ ≤ _ := abs_sub_le _ (∑ k ∈ Finset.range n, f ((k : ℤ) + m)) _
      _ ≤ 2 * C * m + 2 * C := add_le_add h1 h2
      _ = 2 * C * ((m : ℝ) + 1) := by ring
  · intro m ih f hf
    have h1 := ih f hf
    have h2 := w003948 f hf n (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring, abs_sub_comm] at h2
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : |((-(m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    have hm0 : |((-(m : ℤ) : ℤ) : ℝ)| = (m : ℝ) := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg hm
    rw [hm1]
    rw [hm0] at h1
    calc _ ≤ _ := abs_sub_le _ (∑ k ∈ Finset.range n, f ((k : ℤ) + -(m : ℤ))) _
      _ ≤ 2 * C * m + 2 * C := add_le_add h1 h2
      _ = 2 * C * ((m : ℝ) + 1) := by ring

theorem w233215 {D : Type} [Fintype D] [DecidableEq D] (H' : ℕ)
    (g : (D → ℤ) → ℝ) {C : ℝ} (hg : ∀ x, |g x| ≤ C) (a : D) (s : ℤ) :
    |∑ j : D → Fin H', g (fun c => (j c : ℤ)) -
        ∑ j : D → Fin H', g ((fun c => (j c : ℤ)) + Pi.single a s)| ≤
      2 * C * |(s : ℝ)| * (H' : ℝ) ^ (Fintype.card D - 1) := by
  let X : ({c // c ≠ a} → Fin H') → ℤ → D → ℤ := fun r m c =>
    if h : c = a then m else ((r ⟨c, h⟩ : ℕ) : ℤ)
  have w966046 : ∀ (k : Fin H') r,
      (fun c => (((Equiv.funSplitAt a (Fin H')).symm (k, r) c : ℕ) : ℤ)) = X r (k : ℕ) := by
    intro k r
    funext c
    by_cases h : c = a
    · subst h
      simp [X]
    · simp [X, h]
  have hX1 : ∀ r (m : ℤ), X r m + Pi.single a s = X r (m + s) := by
    intro r m
    funext c
    by_cases h : c = a
    · subst h
      simp [X]
    · simp [X, h]
  have split : ∀ F : (D → ℤ) → ℝ, ∑ j : D → Fin H', F (fun c => (j c : ℤ)) =
      ∑ r : {c // c ≠ a} → Fin H', ∑ k : Fin H', F (X r (k : ℕ)) := by
    intro F
    rw [← (Equiv.funSplitAt a (Fin H')).symm.sum_comp, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by rw [w966046]
  rw [split (fun x : D → ℤ => g (x + (Pi.single a s : D → ℤ))), split g, ← Finset.sum_sub_distrib]
  simp only [hX1]
  have inner : ∀ r, |∑ k : Fin H', g (X r ((k : ℕ) : ℤ)) -
      ∑ k : Fin H', g (X r (((k : ℕ) : ℤ) + s))| ≤ 2 * C * |(s : ℝ)| := by
    intro r
    rw [Fin.sum_univ_eq_sum_range (fun m => g (X r (m : ℤ))),
      Fin.sum_univ_eq_sum_range (fun m => g (X r ((m : ℤ) + s)))]
    exact w473005 H' s (fun m => g (X r m)) (fun _ => hg _)
  have hcard : Fintype.card ({c // c ≠ a} → Fin H') = H' ^ (Fintype.card D - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  calc _ ≤ ∑ r, |∑ k : Fin H', g (X r ((k : ℕ) : ℤ)) - ∑ k : Fin H', g (X r (((k : ℕ) : ℤ) + s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : {c // c ≠ a} → Fin H', 2 * C * |(s : ℝ)| := Finset.sum_le_sum fun r _ => inner r
    _ = 2 * C * |(s : ℝ)| * (H' : ℝ) ^ (Fintype.card D - 1) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        push_cast
        ring

theorem w353081 {D : Type} [Fintype D] [DecidableEq D] (H' : ℕ) (g : (D → ℤ) → ℝ) {C : ℝ}
    (hg : ∀ x, |g x| ≤ C) (t : D → ℤ) :
    |∑ j : D → Fin H', g (fun c => (j c : ℤ)) - ∑ j : D → Fin H', g (fun c => (j c : ℤ) + t c)| ≤
      2 * C * (∑ c, |(t c : ℝ)|) * (H' : ℝ) ^ (Fintype.card D - 1) := by
  have key : ∀ S : Finset D, |∑ j : D → Fin H', g (fun c => (j c : ℤ)) -
      ∑ j : D → Fin H', g ((fun c => (j c : ℤ)) + ∑ c ∈ S, Pi.single c (t c))| ≤
        2 * C * (∑ c ∈ S, |(t c : ℝ)|) * (H' : ℝ) ^ (Fintype.card D - 1) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp
    · intro a S ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h2 := w233215 H' (fun x => g (x + ∑ c ∈ S, Pi.single c (t c)))
        (fun x => hg _) a (t a)
      simp only [← add_assoc]
      calc _ ≤ _ := abs_sub_le _
            (∑ j : D → Fin H', g ((fun c => (j c : ℤ)) + ∑ c ∈ S, Pi.single c (t c))) _
        _ ≤ _ := add_le_add ih h2
        _ = _ := by ring
  have := key Finset.univ
  rw [Finset.univ_sum_single] at this
  exact this

end w883580.Field.v690086.w065411
