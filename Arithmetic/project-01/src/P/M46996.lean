import P.M20961

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V.v817492 w439130.w906888 w439130.v274497
open w351061 (ht)

private theorem w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w488754 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)]

private theorem w904142 (K : Type) [Field K] [NumberField K] : 0 ≤ w836812 K := by
  unfold w836812
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem w083531 (K : Type) [Field K] [NumberField K] : 0 ≤ w697787 K := by
  unfold w697787
  linarith [Real.log_natCast_nonneg (finrank ℚ K), w904142 K]

private theorem w994606 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem w351970 (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem w096368 : w075433 := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK w602375 hKW hT w948687 w513829
  refine ⟨(w351970 k K s y).trans (hT.trans (w602375.trans w948687)),
    hK.trans ((w994606 K).trans (hKW.trans w948687)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (w488754 c) (w083531 F))).trans w513829

end w439130.w078010
