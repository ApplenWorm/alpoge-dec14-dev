module
public import P.M93893

@[expose] public section

namespace w387988.w206840

private def w361429 (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def w801943 (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(w361429 ((i : ℕ) + 1) : ℝ), 0]

private theorem w704877 (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem w340259 {t : ℚ} (ht : 0 < t) :
    dist (!₂[(w361429 t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, w361429]
  push_cast
  field_simp
  ring

private theorem w599755 {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : w361429 s = w361429 t) : s = t := by
  rw [w361429, w361429, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem w424155 (i j : Fin 20) :
    ∃ q : ℚ, dist (w801943 i) (w801943 j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold w801943
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, w340259 (hpos j)]⟩
  · exact ⟨_, w340259 (hpos i)⟩
  · exact ⟨_, w704877 _ _⟩

private theorem w133965 : Function.Injective w801943 := by
  intro i j h
  unfold w801943 at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : w361429 ((i : ℕ) + 1) = w361429 ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := w599755 (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem w018718 :
    ¬ Collinear ℝ {w801943 0, w801943 1, w801943 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, w573381⟩
  obtain ⟨r, hr⟩ := w573381 _ (by simp : w801943 1 ∈ _)
  obtain ⟨s, hs⟩ := w573381 _ (by simp : w801943 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [w801943, w361429] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [w801943] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [w801943] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem w639325 : w093026 := by
  choose d hd using w424155
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range w801943, w801943,
    ?_, ⟨w133965, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    w018718⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end w387988.w206840
