import P.M87277
import P.M50120

noncomputable section

namespace w439130.w902588.Height

open Module

namespace w030838

theorem w882628 (d a : ℕ → ℝ) {k J : ℕ} (w492424 : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ w492424] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem w588126 (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem w482369 {la w488808 h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * w488808 ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    w488808 ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < w488808 / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|w488808 / 2 + h * g| + |la|) / (w488808 / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|w488808 / 2 + h * g| + |la|) / (w488808 / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have w708879 : |w488808 / 2 + h * g| + |la| < m * (w488808 / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|w488808 / 2 + h * g| + |la|) / (w488808 / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (w488808 / 2 + h * g)) ≤ m * |w488808 / 2 + h * g| := by
    nlinarith [neg_le_abs (w488808 / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|w488808 / 2 + h * g| + |la|) < m * (m * (w488808 / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left w708879 (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω}

theorem w709998 (X : Frame Ω F) (hK : w407845) (n j : ℤ) (x : w877358 Ω F) :
    (n • X.K + -Finsupp.single x j).v957260 = n * (2 * w236986 Ω F - 2) - j := by
  rw [v211053.w763942, v211053.w354840, v211053.w276862, hK Ω F X]
  simp [v211053.v957260, Finsupp.sum_single_index]
  ring

theorem w589762 (w686387 : w325526) (X : Frame Ω F) (x : w877358 Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (w236986 Ω F : ℤ) ≤ n * (2 * w236986 Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := w686387.w905596 Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [w709998 X w686387.w350606]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change w169090 Ω _ = w169090 Ω _ at heq
  rw [heq] at h
  omega

theorem w287086 (w686387 : w325526) (w888480 : w290107) (hB : v696127 L t) (C : v861911 L F t) {n : ℤ}
    (w057948 : w092911 (C.ν n) (C.X.R n 0)) (x : w877358 Ω F) (J : ℕ)
    (w513829 : n * (2 * w236986 Ω F - 2) < J) : v201174 C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show w169090 Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact w686387.w171880 Ω F _ (by rw [w709998 C.X w686387.w350606]; linarith)
  unfold v201174
  rw [h0]
  exact (w888480 L Ω t hB F (C.ν n) (C.X.R n 0) 0 w057948).1

end w030838

open w030838 in
theorem w199488 : w250775 := by
  intro w686387 w629235 w580181 w888480 hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply w482369 (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have w057948 := (w629235 L Ω F t hB hg C n hn2).1
  have w339744 := (w580181 L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((w236986 Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have w424931 : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      v201174 C n (Finsupp.single x (j : ℤ)) - v201174 C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have w764736 := w882628 (fun j : ℕ => v201174 C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * w236986 Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using w424931 j (w589762 w686387 C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [v201174, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (w424931 j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have w965006 := w287086 w686387 w888480 hB C w057948 x (k + 2 * w236986 Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at w764736
  rw [w965006, ← Finset.sum_mul, w588126] at w764736
  have w579418 : v201174 C n 0 = w180682 (C.ν n) (C.X.R n 0) := by simp [v201174]
  rw [w579418, w339744] at w764736
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have w942730 : (k : ℝ) = 2 * ((w236986 Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, w942730] at w764736
  nlinarith [w764736]

end w439130.w902588.Height
