import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w178761
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

variable {A : v746865} {d : v622112 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma w327087 (κ : ℝ) (x y : σ × Fin n) : v376252 σ n κ x y = v376252 σ n κ y x := by
  unfold v376252
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma w491004 (S : w143928 d n) (a b : σ × Fin n → ℝ) : w915440 S a b = w915440 S b a := by
  unfold w915440
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [w327087]; ring

lemma w581628 (S : w143928 d n) (a b : σ × Fin n → ℝ) :
    w915440 S (fun x => a x - b x) (fun x => a x - b x) = w915440 S a a + w915440 S b b - 2 * w915440 S a b := by
  have h : w915440 S (fun x => a x - b x) (fun x => a x - b x) =
      w915440 S a a - w915440 S a b - w915440 S b a + w915440 S b b := by
    simp only [w915440, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, w491004 S b a]; ring

lemma w206583 {X : Type*} [MetricSpace X] [w903466 X] (x : X) : w903466.w530770 x x = w903466.w225675 x ^ 2 := by
  unfold w903466.w530770; rw [dist_self]; ring

theorem w101745 : w272088 := by
  intro A d n S σ _ _ P E a b hP hU
  have w512847 := S.w870895 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      w903466.w530770 (S.ζ P E u) (S.ζ P E v) = w915440 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => w512847.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      w903466.w225675 (S.ζ P E u) ^ 2 = w915440 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, w206583]
  have hs := w581628 S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = w915440 S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold w903466.w530770; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold w113447; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold w113447
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold w903466.w225675; exact dist_nonneg)]

lemma row (S : w143928 d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma w159508 (S : w143928 d n) (c : σ × Fin n → ℝ) :
    w915440 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.w963999
  have step : w915440 S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold w915440
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold v376252
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have w053551 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 w053551 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right w053551 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem w875906 : w736866 := by
  intro A d n S σ _ _ a b
  have key := w159508 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.w963999; positivity
  unfold w113447
  by_cases h0 : 0 ≤ w915440 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem w332430 : w308215 := fun _ _ => w101745
theorem w486522 : w600413 := fun _ _ => w875906

end w439130.E.v208099.w727035.w178761
