import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace w857693

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem w512866 (D : v211053 L K) (h : ∀ Q, 0 ≤ D Q) (P : w877358 L K) : D P ≤ D.v957260 := by
  classical
  unfold v211053.v957260 Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem w282706 (hC : w325526) (D : v211053 L K) (P : w877358 L K) (h : 2 * (w236986 L K : ℤ) ≤ D.v957260) :
    ∃ q ∈ w169090 L D, q ≠ 0 ∧ P.v121985 q = -(D P) := by
  have hI := hC.w335429
  have hnb := hC.w905596 L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : w169090 L (D - Finsupp.single P 1) < w169090 L D := by
    refine lt_of_le_of_ne (w916034 hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra w713276
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm w713276), sub_zero]
  rw [hQP] at hQ
  have w190203 : q ≠ 0 := fun h => hQ (Or.inl h)
  have w501449 : P.v121985 q < -((D - Finsupp.single P 1 : v211053 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have w112245 := (P.w428718 w190203).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at w501449
  exact ⟨q, hqm, w190203, by omega⟩

end w857693

theorem w705344 : w911022 := by
  classical
  intro hC w538962 w784561 L K _ _ _ _ X E φ e ζ d s hP P w203611
  have hI := hC.w335429
  have hM := hC.w633397
  have hfr := (w784561 L K X E φ e ζ d s hP).2.1
  have w375690 := (w784561 L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.w581873 L K _
  obtain ⟨O', w344714, w132714⟩ := (w538962 L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : w877358 L K, Q.v494659 (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.v121985 q + 2 * X.K P + 2 := by
    intro q hq w190203
    have := (P.w428718 w190203).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w203611] at this
    omega
  have w060464 : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.v121985 q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, w190203, rfl⟩ := (w132714 j).1 hj
      exact ⟨q, hq, w190203, (Int.toNat_of_nonneg (by linarith [hpos q hq w190203])).symm⟩
    · rintro ⟨q, hq, w190203, w516914⟩
      exact ⟨P.v121985 q, (w132714 _).2 ⟨q, hq, w190203, rfl⟩, by rw [w516914]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, w190203, rfl⟩ := (w132714 a).1 ha
    obtain ⟨q', hq', w363424, rfl⟩ := (w132714 b).1 hb
    have h1 := hpos q hq w190203
    have h2 := hpos q' hq' w363424
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.v121985 q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.v121985 q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (w060464 j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, w344714, hfr]
  · intro n hn
    obtain ⟨q, hq, w190203, w516914⟩ := (w060464 n).1 hn
    have h1 := hpos q hq w190203
    have w157548 := hC.w962636 L K q w190203
    have hle := w857693.w512866 (v964276 L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.w428718 w190203).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, v432712 hC.w907986 w190203]
        linarith) P
    rw [v211053.w763942, w157548, zero_add, Finsupp.add_apply, v432712 hC.w907986 w190203] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, w203611] at hle
    constructor <;> omega
  · intro j hj1 w080892
    rw [w060464]
    have hs1 : v211053.v957260 (Finsupp.single P (1 : ℤ) : v211053 L K) = 1 := by simp [v211053.v957260]
    have w413458 := hP.deg
    obtain ⟨q, hq, w190203, w884245⟩ := w857693.w282706 hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [v211053.w670036, v211053.w276862, hs1]; omega)
    refine ⟨q, ?_, w190203, ?_⟩
    · refine w916034 hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [w884245]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, w203611]
      ring
  · intro hg1
    rw [w060464]
    have h0 : (w169090 L (0 : v211053 L K)) ≠ ⊥ := by
      intro h
      have := w990532 (F := K) hI hC.w041664 (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : w169090 L X.K ≠ ⊥ := by
      intro h
      have w181890 := hC.w263489 L K X 0
      rw [sub_zero, h, hg1] at w181890
      simp [v211053.v957260] at w181890
      have := hC.w581873 L K 0
      exact h0 (Submodule.finrank_eq_zero.1 w181890)
    obtain ⟨ω, hω, w038838⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have w836354 := (hI L K X.K ω).1 hω
    have w157548 := hC.w962636 L K ω w038838
    have hle := w857693.w512866 (v964276 L ω + X.K) (fun Q => by
        have := (Q.w428718 w038838).1 (w836354 Q)
        rw [Finsupp.add_apply, v432712 hC.w907986 w038838]
        linarith) P
    rw [v211053.w763942, w157548, zero_add, hC.w350606 L K X, hg1, Finsupp.add_apply,
      v432712 hC.w907986 w038838] at hle
    have w811394 := (P.w428718 w038838).1 (w836354 P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ w038838, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.w428718 (pow_ne_zero _ w038838), Q.v182947 hM w038838]
      have := (Q.w428718 w038838).1 (w836354 Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.v182947 hM w038838]
      push_cast at hle ⊢
      linarith

end w439130.w902588.w526801
