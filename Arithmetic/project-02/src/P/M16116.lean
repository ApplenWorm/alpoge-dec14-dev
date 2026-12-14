import P.M87277
import P.M50120

noncomputable section

namespace w439130.w902588.Height

open Module v581810
open scoped Classical

namespace w496055

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem w221478 (x : w877358 k F) : v211053.v957260 (Finsupp.single x (1 : ℤ) : v211053 k F) = 1 := by
  unfold v211053.v957260
  rw [Finsupp.sum_single_index rfl]

theorem w073840 {E : v211053 k F} (hE : 0 ≤ E) : 0 ≤ E.v957260 :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [w030724 k F]

theorem w366115 (hC : w325526) (Φ : Frame k F) (D : v211053 k F) (x : w877358 k F) :
    finrank k (w169090 k D) ≤ finrank k (w169090 k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.w263489 k F Φ D
  have h2 := hC.w263489 k F Φ (D - Finsupp.single x 1)
  have hd : v211053.v957260 (D - Finsupp.single x 1) = D.v957260 - 1 := by rw [v211053.w670036, w221478]
  have hle : w169090 k (Φ.K - D) ≤ w169090 k (Φ.K - (D - Finsupp.single x 1)) := by
    apply w916034 (k := k) (F := F) hC.w335429
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.w581873 k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω}

def w767388 (C : v861911 L F t) (η : ℝ) (E : v211053 Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.v957260 * η - c ≤ v201174 C n 0 - v201174 C n E ∧
    (0 ≤ η → ∀ a ≥ c, w961709 (C.ν n) (C.X.R n (-E)) a → w961709 (C.ν n) (C.X.R n 0) a)

omit [w030724 Ω F] in
theorem w081718 (C : v861911 L F t) (η : ℝ) : w767388 C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [v211053.v957260], fun _ _ _ h => by simpa using h⟩⟩

theorem w696768 (hC : w325526) (hA : w900823) (w888480 : w290107) (hB : v696127 L t)
    (C : v861911 L F t) (w955620 : ∀ n ≥ (2 : ℤ), w092911 (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : v211053 Ω F} (hE : 0 ≤ E) (x : w877358 Ω F)
    (w361782 : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ v201174 C n E - v201174 C n (E + Finsupp.single x 1))
    (hg : w767388 C η E) : w767388 C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, w745764⟩ := hg
  obtain ⟨c', n₁, hs⟩ := w361782
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have w143865 : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ w143865
  obtain ⟨w674330, w399631⟩ := w745764 n w143865
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have w240097 : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have w795580 : v211053.v957260 (E + Finsupp.single x 1) = E.v957260 + 1 := by
    rw [v211053.w763942, w221478]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => w399631 hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [w795580]
    push_cast
    nlinarith
  ·
    set D : v211053 Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = w169090 Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = w169090 Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : w169090 Ω (D - Finsupp.single x 1) ≤ w169090 Ω D := by
      apply w916034 (k := Ω) (F := F) hC.w335429
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have w635673 : w169090 Ω D ≤ C.X.R n 0 := by
      apply w916034 (k := Ω) (F := F) hC.w335429
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := w366115 hC C.X D x
    have hfin : FiniteDimensional Ω (w169090 Ω D) := hC.w581873 Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (w169090 Ω (D - Finsupp.single x 1)) = finrank Ω (w169090 Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have w057948 := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (w955620 n hn2) w635673
      refine (w888480 L Ω t hB F (C.ν n) _ a w057948).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ v201174 C n E - v201174 C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : v201174 C n E = w180682 (C.ν n) (w169090 Ω D) := rfl
      have e2 : v201174 C n (E + Finsupp.single x 1) = w180682 (C.ν n) (w169090 Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem w002602 {k F : Type} [Field k] [Field F] [Algebra k F] {E : v211053 k F} (hE : 0 ≤ E)
    (x : w877358 k F) : E x ≤ E.v957260 := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact w073840 hE

theorem w096066 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
    {t : Ω} (hC : w325526) (hA : w900823) (w888480 : w290107) (hB : v696127 L t) (C : v861911 L F t)
    (w955620 : ∀ n ≥ (2 : ℤ), w092911 (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, w103443 C x h → η ≤ h)
    (w815617 : ∀ x, ∃ h, w103443 C x h)
    (w886503 : ∀ x h, w103443 C x h → ∀ E ≥ (0 : v211053 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ v201174 C n E - v201174 C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : v211053 Ω F), w767388 C η E := by
  suffices H : ∀ m : ℕ, ∀ E : v211053 Ω F, 0 ≤ E → E.v957260 = m → w767388 C η E by
    intro E hE
    exact H E.v957260.toNat E hE (by have := w073840 hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := w002602 hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact w081718 C η
  | succ m ih =>
    intro E hE hd
    have w713276 : E ≠ 0 := by
      rintro rfl
      simp [v211053.v957260] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr w713276
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have w636585 : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : v211053.v957260 (E - Finsupp.single x 1) = m := by
      rw [v211053.w670036, w221478, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := w815617 x
    have := w696768 hC hA w888480 hB C w955620 (hη x h hh) w636585 x (w886503 x h hh _ w636585) (ih _ w636585 hd₀)
    rwa [sub_add_cancel] at this

end w496055

theorem w852426 : w525265 := by
  intro hC hA w955620 w888480 w815617 w886503 L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := w496055.w096066 hC hA w888480 hB C (fun n hn => (w955620 L Ω F t hB hg C n hn).1) hη
    (w815617 L Ω F t hB hg C) (w886503 L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end w439130.w902588.Height
