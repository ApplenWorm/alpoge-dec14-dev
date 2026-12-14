module

public import P.M54562
public import P.M40518
public import P.M35098
public import P.M47444

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

variable {A : v746865} (d : v622112 A)

theorem w130686 (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using w688138 2 H m

theorem w289911 {k : ℕ} (E : w494126 A k) (hR : 1 ≤ E.w492462) {e : ℕ} (he : e ≤ 2 * E.w492462 + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.w884184 P (w982506.v924429 E e) (w982506.v073241 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
  have h := w982506.w375583 E d hR he s
  have h0 := d.nonpos _ (v746865.w797744 E.tov999155 E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem w714885 {C : ℝ} (hC : 90 ≤ C) : d.w755707 C := by
  intro k E e he hR
  have hm := w130686 E.H E.w492462
  refine ⟨?_, fun P => A.w884184 P (w982506.v924429 E e) (w982506.v073241 E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => w982506.w813951 E d h e⟩
  · have h := w982506.w375583 E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := w289911 d E hR he s
    nlinarith

theorem w579091 {C : ℝ} (hC : 90 ≤ C) : d.w908431 C := by
  intro k E
  refine ⟨w982506.w336717 E, w982506.w810437 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => w982506.w877675 E h hp hp', fun p hp => w982506.w284318 E h hp⟩⟩
  have hm := w130686 E.H E.w492462
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hR
  · have : ∀ P ∈ s, w982506.w336717 E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := w982506.w099896 E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.w492462 := hR
    calc ∑ P ∈ s, w982506.w336717 E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.w492462),
            A.w884184 P (w982506.v924429 E (j + 1)) (w982506.v073241 E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (w982506.w099896 E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.w492462), ∑ P ∈ s,
            A.w884184 P (w982506.v924429 E (j + 1)) (w982506.v073241 E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.w492462), (∑ v, d.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.w492462 + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact w289911 d E hR1 hj' s
      _ = 2 * E.w492462 * (∑ v, d.D (E.z v) + 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.w492462 * (∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end w883580.v602443
