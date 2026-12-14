import P.M63639

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.w906888.w487073 w439130.v274497
open w351061 (ht)

namespace w046173

private theorem w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w488754 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)]

private theorem w421617 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem w337482 (w378092 : w376003) (d L : ℕ) : 2 ^ 2 ^ L ≤ w903182 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (w378092 d _)

end w046173

open w046173 in
theorem w541444 : w046173 := by
  intro _ hnext w127870 w378092 w455764 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize w659003 hL w647923 w285666
  have hrel : w739731 (w903182 d L) (w903182 d L * v319926 c) (w913974 k d x₀ ∘ 𝓛.e) :=
    w127870 k F d n L x₀ 𝓛 c hd h0 h1 hsize w659003 (by omega) hL w647923 w285666
  obtain ⟨w172253, c', hsz', hst', hs', w774704⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (w337482 w378092 d L) hsize) w659003 hrel
  refine ⟨w172253, c', by omega, hmono _ _ w172253 _ _ (w455764 d L) hsz', hst', ?_⟩
  exact w774704.trans (w421617 _ d (w488754 c))

end w439130.w078010
