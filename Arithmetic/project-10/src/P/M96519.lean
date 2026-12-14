module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w870641 {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem w554420 {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, w869347 (P q) = ((U.filter P).card : ℝ) := by
  simp [w869347, Finset.sum_boole]

theorem w256992 : w272838 := by
  classical
  intro w790002 w127033 w674138 w602375 C₁ C₂ w246785 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (w674138 1 (Y * X) (X ^ 2)).toFinset ∪
    (w674138 (-1) (Y * X) (X ^ 2)).toFinset with hU
  have w612980 : ∀ q ∈ U, w160820 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, w866074,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have w040044 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, w160820 q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have w904298 : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right w904298 (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, w866074, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, w869347 (w102580 q.1 q.2 ∧ (w481203 f q.1 q.2 : ℝ) ≤ X) := by
    rw [w554420]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (w612980 q hq).1, hN⟩, (w612980 q hq).2⟩
  have htail : |∑ q ∈ U, (w869347 (w102580 q.1 q.2 ∧
        (w481203 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w838486 f X m q.1 q.2)| ≤
      9 * (w843416 n : ℝ) ^ 2 * w511098 C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, w869347 (w841056 f X Y q.1 q.2) *
          (9 * 3 ^ (w825106 q.1 q.2).primeFactors.card) ≤
        w869347 (w841056 f X Y q.1 q.2) *
          (9 * ((w843416 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold w869347
      split_ifs with h
      · gcongr
        exact w602375 f n X Y hX hY q.1 q.2 h
      · simp
    have w725415 := w246785 f n X Y hY hYX (U.filter fun q => w841056 f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have w354342 : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |w869347 (w102580 q.1 q.2 ∧
            (w481203 f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w838486 f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, w869347 (w841056 f X Y q.1 q.2) *
            (9 * 3 ^ (w825106 q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => w790002 f X Y hY q.1 q.2 (w612980 q hq).1
      _ ≤ ∑ q ∈ U, w869347 (w841056 f X Y q.1 q.2) *
            (9 * ((w843416 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => w841056 f X Y q.1 q.2).card : ℝ) *
            (9 * ((w843416 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, w554420]
      _ ≤ w511098 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((w843416 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [w354342]; ring
  have w144707 : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, w838486 f X m q.1 q.2 -
        w191135 * w571709 f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, w838486 f X m q.1 q.2 -
            w191135 * w571709 f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => w127033 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U w612980
            (w040044 m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact w870641 (by linarith)
  have hsplit : (S.card : ℝ) -
      w191135 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w571709 f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (w869347 (w102580 q.1 q.2 ∧ (w481203 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w838486 f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, w838486 f X m q.1 q.2 -
        w191135 * w571709 f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end w387988.w007212
