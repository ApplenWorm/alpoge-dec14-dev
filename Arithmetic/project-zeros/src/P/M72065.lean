module

public import P.M81139

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w380700 (hM : M.v296260 = 1) {z : M.F} {w669257 : ℕ} (hz : w327685 z w669257) :
    w225675 (z.v933416 w669257) ≤ ((2 * w669257 : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * w669257 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.v933416 w669257).step (-((2 * w669257 : ℕ) : ℝ)) = ⊤ := by
    rw [w560912.w328518]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg w669257 : (0 : ℝ) ≤ w669257)]
  have h2 : ∀ a > ((2 * w669257 : ℕ) : ℝ), (z.v933416 w669257).step a = ⊥ := by
    intro a ha
    rw [w560912.w328518, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((w669257 : ℤ) : ℝ) + 1 < a - w669257 + 1 := by push_cast at ha ⊢; linarith
    have w005232 : (w669257 : ℤ) + 1 ≤ ⌈a - (w669257 : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast w005232
  have hsq := w560912.w757145 h1 h2
  rw [w322504.w948958, hM, mul_one] at hsq
  have hn : 0 ≤ w225675 (z.v933416 w669257) := dist_nonneg
  nlinarith

theorem w752992 {w669257 b : ℕ} (B : ℕ → w657597 M) : 0 ≤ w243430 w669257 b B := by
  unfold w243430
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).v857391 := by
    rw [← (B i).w453610 (p := ((1 : K), (0 : K))) (by simp)]
    exact w322504.w847496 _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end w920300.w403676.v774328
