import P.M54676

namespace w439130.w902588.Height.w854912

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
theorem w221478 (P : w877358 k F) (n : ℤ) : v211053.v957260 (Finsupp.single P n) = n := by
  simp [v211053.v957260, Finsupp.sum_single_index]

theorem w088452 (hC : w325526) {E : v211053 k F} {f g : F} {P : w877358 k F} (hf : f ∈ w169090 k E)
    (hg : P.v121985 g = E P) : P.v494659 0 (f * g) := by
  have h1 := (hC.w335429 k F E f).mp hf P
  have h2 : P.v494659 (E P) g := Or.inr hg.ge
  have := P.w058150 hC.w633397 h1 h2
  rwa [neg_add_cancel] at this

theorem w211205 (hC : w325526) (E : v211053 k F) (hg : w236986 k F = 0) (hE : E.v957260 = 0) :
    ∃ s ∈ w169090 k E, s ≠ 0 ∧ ∀ P : w877358 k F, P.v121985 s = -E P := by
  have h1 := hC.w556807 k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have w713276 : w169090 k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.w171880 k F (E - Finsupp.single P 1) (by rw [v211053.w670036, hE, w221478]; norm_num)
  have hsP : s ∉ w169090 k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.w335429] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.w428718 hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.v121985 s) := fun h => hQ ((Q.w428718 hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem w564847 (hC : w325526) (E B : v211053 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (w795580 : 2 * (w236986 k F : ℤ) ≤ (E - B).v957260 + 1) (P : w877358 k F) (hP : P ∈ B.support) :
    ∃ f ∈ w169090 k E, f ≠ 0 ∧ P.v121985 f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.v494659 (-(E Q) + 1) f := by
  have hnb := hC.w905596 k F (E - B + Finsupp.single P 1) P (by rw [v211053.w763942, w221478]; exact w795580)
  rw [add_sub_cancel_right] at hnb
  have hle : w169090 k (E - B) ≤ w169090 k (E - B + Finsupp.single P 1) :=
    w916034 hC.w335429 (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : w169090 k (E - B) < w169090 k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have w029106 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have w638418 := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.w335429] at hf hf'
  push Not at hf'
  obtain ⟨w828684, w307765⟩ := hf'
  have w053512 : w828684 = P := by
    by_contra w713276
    exact w307765 (by simpa [Finsupp.single_apply, Ne.symm w713276] using hf w828684)
  subst w053512
  have a := (w828684.w428718 w029106).mp (hf w828684)
  have b : ¬ (-(E w828684 - B w828684) ≤ w828684.v121985 f) := fun h => w307765 ((w828684.w428718 w029106).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, w638418] at a b
  refine ⟨f, ?_, w029106, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.w335429]
    intro Q
    refine Q.w826404 ?_ (hf Q)
    by_cases hQP : Q = w828684
    · subst hQP; simp [w638418]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.w826404 (by omega) h

theorem v767216 (hC : w325526) (P : w877358 k F) : P.val (0 : F) = 0 := by
  simpa using P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (0 : k)

theorem w873772 (hC : w325526) (E B : v211053 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (w795580 : 2 * (w236986 k F : ℤ) ≤ (E - B).v957260 + 1) (g : w877358 k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.v121985 (g P) = E P) (c : w877358 k F → k) :
    ∃ f ∈ w169090 k E, ∀ P ∈ B.support, P.v494659 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ w169090 k E, f ≠ 0 ∧ P.v121985 f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.v494659 (-(E Q) + 1) f := fun P hP => w564847 hC E B hB w795580 P hP
  choose! e he using hb
  have hM := hC.w633397
  have hA := hC.w252861
  have hunit : ∀ P ∈ B.support, P.v121985 (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have w579418 : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.v494659 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.w058150 hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.v494659 (E Q) (g Q))
    exact Q.w826404 (by omega) this
  set a : w877358 k F → k := fun P => P.val (e P * g P) with w112074
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.v385516 hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.v494659 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.w479887 hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.w058150 hM (Q.w133803 hC.w041664 (c P * (a P)⁻¹)) (w579418 P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.w058150 hM (Q.w133803 hC.w041664 (c Q * (a Q)⁻¹))
        (Q.w424189 hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.v994837 hM hA hC.w041664 hC.w701526 key⟩
  have h2 := hA k F Q 0 _ _ (Q.w826404 (by norm_num) key) (Q.w133803 hC.w041664 (c Q))
  rwa [sub_add_cancel] at h2

end w439130.w902588.Height.w854912
