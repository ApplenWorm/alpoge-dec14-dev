import P.M83051

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private lemma w300063 (hC : w620385) (P : w877358 k F) : P.v121985 (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma w192532 (hM : w458836) (hC : w620385) (P : w877358 k F) {a : F} (ha : a ≠ 0) :
    P.v121985 a⁻¹ = -P.v121985 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w300063 hC P] at h
  omega

private lemma w176807 (hM : w458836) (hC : w620385) (P : w877358 k F) {a : F} (ha : a ≠ 0) :
    P.v121985 (-a) = P.v121985 a := by
  have h1 : P.v121985 (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma w997219 (hM : w458836) (hC : w620385) (P : w877358 k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.v121985 (z ^ n) = n * P.v121985 z := by
  induction n with
  | zero => simp [w300063 hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma w762136 (hM : w458836) (hA : w290944) (hC : w620385) (P : w877358 k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.v121985 a < P.v121985 b) :
    a + b ≠ 0 ∧ P.v121985 (a + b) = P.v121985 a := by
  have hnb := w176807 hM hC P hb
  have hs : P.v494659 (P.v121985 a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra w713276
  have hlt : P.v121985 a + 1 ≤ P.v121985 (a + b) := by omega
  have hsum : P.v494659 (P.v121985 a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma w158603 (hS : w186089) (hM : w458836) (hC : w620385) {P Q : w877358 k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.v121985 z ∧ Q.v121985 z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), w192532 hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), w192532 hM hC Q hb]
    omega

private lemma w640039 (hS : w186089) (hM : w458836) (hA : w290944) (hC : w620385) (hR : w420554)
    (P : w877358 k F) (T : Finset (w877358 k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.v121985 u ∧ ∀ Q ∈ T, Q.v121985 u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.v494659 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [w877358.v494659, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [w192532 hM hC P hx'.1]
    omega
  | @insert Q T w869645 ih =>
    have w790002 : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, w595624, w083031⟩ := ih w790002
    obtain ⟨z, hz, hPz, hQz⟩ := w158603 hS hM hC hPQ
    by_cases w611094 : Q.v121985 y < 0
    · refine ⟨y, hy, w595624, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact w611094
      · exact w083031 Q' hQ'
    push Not at w611094
    set N := T.sup fun Q' => (-(Q'.v121985 y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have w472461 : ∀ Q' : w877358 k F, Q'.v121985 (z ^ r) = (r : ℤ) * Q'.v121985 z :=
      fun Q' => w997219 hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have w997735 : Q.v121985 (z ^ r) < Q.v121985 y := by
      rw [w472461]; nlinarith
    obtain ⟨hu, w659561⟩ := w762136 hM hA hC Q hzr hy w997735
    rw [add_comm] at hu w659561
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.v494659 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [w472461]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [w659561, w472461]; nlinarith
    have w879846 := w083031 Q' hQ'
    by_cases w500641 : 0 ≤ Q'.v121985 z
    · have hlt : Q'.v121985 y < Q'.v121985 (z ^ r) := by rw [w472461]; nlinarith
      rw [(w762136 hM hA hC Q' hy hzr hlt).2]
      exact w879846
    · push Not at w500641
      have hle : (((-(Q'.v121985 y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.v121985 y)).toNat) hQ')
      have w547274 : -(Q'.v121985 y) ≤ (((-(Q'.v121985 y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.v121985 (z ^ r) < Q'.v121985 y := by rw [w472461]; nlinarith
      have h := (w762136 hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, w472461]
      nlinarith

theorem w712477 : w769398 := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, w577635, hT⟩ := w640039 hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, w577635, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end w439130.w902588
