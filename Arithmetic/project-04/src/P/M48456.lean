import Mathlib
import P.M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w802212

open MvPolynomial w733392.G w733392.E

lemma w699770 (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : w515026 z = v746011 w := by
  apply Finset.ext; intro i
  simp only [w515026, v746011, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma w750503 {w871030 : Type} [Field w871030] (η : Fin 10 → w871030) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (w028712 w c j) = if j < w then η j - (c j : w871030) * η w else η j := by
  unfold w028712
  split_ifs <;> simp

lemma w848117 {w871030 : Type} [Field w871030] [CharZero w871030] (d0 : Derivation ℚ w871030 w871030) (s : Finset (Fin 10))
    (a : Fin 10 → w871030) (d : Fin 10 → Derivation ℚ w871030 w871030) (x : w871030) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end w733392.X.w802212

namespace w733392.X

open MvPolynomial w733392.G w733392.E

theorem w635920 (w984677 : w138863) (h1b : w316281) (w340827 : w885529) : w562607 := by
  intro F _ _ z δ ξ m w871030 _ _ η hG w hw l d hd hex w314287 w211270 w795580
  classical
  have w718680 := w802212.w699770 z w hw
  have w595136 : w314287 ≠ 0 := by
    rintro rfl; simp at w795580
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, w425870⟩ := hex
    by_cases w116273 : i = w
    · left; rw [← w116273]; exact w425870
    · right
      refine ⟨i, ?_, w425870⟩
      rcases lt_or_gt_of_ne w116273 with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, w713276, hlead⟩ :=
    w984677 10 w w314287 w595136 (w718680 ▸ w211270) w871030 (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (w314287.totalDegree + 1) hcb w314287).1]; exact w795580
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ w871030 w871030 := d w + ∑ i ∈ s, (c i : w871030) • d i with hD
  have hwz : w.val < z := by omega
  have w657853 : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [w802212.w750503, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have w763468 : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, w802212.w848117]
    by_cases w462557 : j = w
    · subst w462557
      rw [w657853, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have w350317 : j < w := by
        rcases lt_or_gt_of_ne w462557 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [w802212.w750503, if_pos w350317, if_neg w462557, map_sub, Derivation.leibniz,
        w657853, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : w871030)) = 0 := by
        have : ((c j : w871030)) = algebraMap ℚ w871030 (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg w462557, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, w350317⟩
  have hE : w101243 z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, w763468 j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := w340827 F w871030 z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have w811978 : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [w811978, hD, w802212.w848117]
  convert w713276 using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end w733392.X
