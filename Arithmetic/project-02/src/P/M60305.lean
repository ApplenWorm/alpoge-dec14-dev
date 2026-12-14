import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

namespace w367017

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)

private theorem w726307 {z : F} (hz : P.v121985 z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.v511322] at hz
  exact absurd hz (by norm_num)

private theorem w625957 (hM : w458836) (hC : w620385) {z : F} (hz : P.v121985 z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.v494659 n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.w107207 hM hC hc, P.w674486 hM (w726307 P hz), hz, mul_one]
    exact hi

private theorem w795459 (hM : w458836) {z g : F} (hz : P.v121985 z = 1) (hg : P.v494659 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.v494659 n (z ^ N * g) := by
  have h1 : P.v494659 N (z ^ N) :=
    Or.inr (by rw [P.w674486 hM (w726307 P hz), hz, mul_one])
  exact P.w826404 hN (by simpa using P.w058150 hM h1 hg)

private theorem w334788 (hM : w458836) (hA : w290944) (hC : w620385) {z g : F} (hz : P.v121985 z = 1)
    (c : ℤ → k) (hg : P.v494659 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.v494659 m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.w479887 hA _ m _ fun i hi =>
      w625957 P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (w795459 P hM hz hg hmN)

private theorem w429027 (hM : w458836) (hA : w290944) (hC : w620385) {z g : F}
    (hz : P.v121985 z = 1) (c : ℤ → k) (hg : P.v494659 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have w333658 := w726307 P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have w220781 := w334788 P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have w672386 : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.w621548 hM w220781
      rw [← h1] at h2
      have w713276 : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ w333658)
      rw [P.w428718 w713276, P.w107207 hM hC hc, P.w674486 hM w333658, hz] at h2
      omega
    rw [w672386, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases w588651 : i = m
    · rw [w588651]
      exact w672386
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem w324471 (hM : w458836) (hV : w424825) {z : F}
    (hz : P.v121985 z = 1) (f : F) (n : ℕ) :
    P.v494659 0 (P.v706487 z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.v121985 f) (P.v121985 f + n), algebraMap k F (P.v010477 z i f) * z ^ i) +
        z ^ (P.v121985 f + n) * P.v706487 z f n := by
  have w333658 := w726307 P hz
  induction n with
  | zero =>
    have hr : P.v706487 z f 0 = f * z ^ (-P.v121985 f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ w333658), P.w674486 hM w333658, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ w333658), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.v706487 z f (n + 1) =
        (P.v706487 z f n - algebraMap k F (P.val (P.v706487 z f n))) / z := rfl
    have w639332 : P.v010477 z (P.v121985 f + n) f = P.val (P.v706487 z f n) := by
      have hn : ¬P.v121985 f + n < P.v121985 f := by omega
      unfold w877358.v010477
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.v494659 (-1) z⁻¹ := Or.inr (by rw [P.w926864 hM w333658, hz])
      simpa using P.w058150 hM (P.w086193 hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.v121985 f ≤ P.v121985 f + n),
        Finset.sum_insert Finset.right_notMem_Ico, w639332, hr, zpow_add_one₀ w333658]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem w030700 (hM : w458836) (hV : w424825) {z f : F}
    (hz : P.v121985 z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.v121985 f) (N : ℤ) :
    ∃ g, P.v494659 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.v010477 z i f) * z ^ i) + z ^ N * g := by
  have w333658 := w726307 P hz
  have w800715 : ∀ i < P.v121985 f, P.v010477 z i f = 0 := fun i hi => by
    unfold w877358.v010477
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.v121985 f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ w333658), P.w674486 hM w333658, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [w800715 i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ w333658),
        one_mul]
  · obtain ⟨h0, w354342⟩ := w324471 P hM hV hz f (N - P.v121985 f).toNat
    have hN' : P.v121985 f + ((N - P.v121985 f).toNat : ℤ) = N := by omega
    rw [hN'] at w354342
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [w800715 i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact w354342

private theorem w422358 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825) (z : F) (n : ℕ) :
    P.v706487 z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.v706487 z 0 (n + 1) =
        (P.v706487 z 0 n - algebraMap k F (P.val (P.v706487 z 0 n))) / z := rfl
    have w573381 : P.val (0 : F) = 0 := by
      simpa using P.w154774 hM hA hC hV (0 : k)
    rw [hr, ih, w573381, map_zero, sub_zero, zero_div]

end w367017

theorem w500542 : w357586 := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold w877358.v010477; simp only [hi, ↓reduceIte], ?_⟩
    unfold w877358.v010477
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro w573381
    have h0 := (w367017.w324471 P hM hV hz f 0).1
    have h1 := P.w086193 hV h0
    rw [w573381, map_zero, sub_zero] at h1
    have w333658 := w367017.w726307 P hz
    have hr : P.v706487 z f 0 = f * z ^ (-P.v121985 f) := rfl
    have w713276 : P.v706487 z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ w333658)
    rw [P.w428718 w713276, hr, hM k F P _ _ hf (zpow_ne_zero _ w333658), P.w674486 hM w333658, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have w800715 : ∀ i < P.v121985 f, P.v010477 z i f = 0 := fun i hi => by
      unfold w877358.v010477
      simp only [hi, ↓reduceIte]
    by_cases w029106 : f = 0
    · have w639332 : ∀ i, P.v010477 z i f = 0 := fun i => by
        unfold w877358.v010477
        split_ifs
        · rfl
        · rw [w029106, w367017.w422358 P hM hA hC hV]
          simpa using P.w154774 hM hA hC hV (0 : k)
      have hsum := hf.symm.trans w029106
      refine ⟨fun i _ => w639332 i, fun i hi => ?_⟩
      rw [w639332 i, eq_comm]
      exact w367017.w429027 P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have w112245 : P.v494659 m f := by
        rw [hf]
        exact w367017.w334788 P hM hA hC hz c hg hmN
      have hm : m ≤ P.v121985 f := (P.w428718 w029106).mp w112245
      refine ⟨fun i hi => w800715 i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', w354342⟩ := w367017.w030700 P hM hV hz w029106 hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.v010477 z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.v010477 z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.v010477 z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← w354342, ← hf, sub_self]
      exact sub_eq_zero.mp (w367017.w429027 P hM hA hC hz _
        (P.w305260 hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end w439130.w902588
