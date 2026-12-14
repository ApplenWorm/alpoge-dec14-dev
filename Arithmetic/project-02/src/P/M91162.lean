import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

namespace w461620

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w211205 (hC : w325526) (E : v211053 k F) (P : w877358 k F)
    (h : 2 * (w236986 k F : ℤ) ≤ E.v957260) : ∃ f ∈ w169090 k E, f ≠ 0 ∧ P.v121985 f = -E P := by
  have hn := hC.w905596 k F E P h
  have := hC.w581873 k F (E - Finsupp.single P 1)
  have hnot : ¬ w169090 k E ≤ w169090 k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have w029106 : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.w335429
  have hE := (hI k F E f).mp hf
  have w745764 : ¬ ∀ Q : w877358 k F, Q.v494659 (-((E - Finsupp.single P 1 : v211053 k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at w745764
  obtain ⟨Q, hQ⟩ := w745764
  have hQP : Q = P := by
    by_contra w713276
    apply hQ
    have hs : (E - Finsupp.single P 1 : v211053 k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => w713276 h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, w029106, ?_⟩
  have h1 := (Q.w428718 w029106).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : v211053 k F) Q) ≤ Q.v121985 f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem w769203 (hC : w325526) (Q : w877358 k F) {a : F} (h : Q.v494659 1 a) : Q.val a = 0 :=
  Q.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (by simpa using h)

theorem v422543 (hC : w325526) (Q : w877358 k F) {a : F} (ha : a ≠ 0) (h : Q.v121985 a = 0) :
    Q.val a ≠ 0 := by
  intro w573381
  have h1 := Q.w086193 hC.w701526 ((Q.w428718 ha).mpr h.ge)
  rw [w573381, map_zero, sub_zero, Q.w428718 ha] at h1
  omega

omit [w030724 k F] in
theorem w221478 (P : w877358 k F) (a : ℤ) : v211053.v957260 (Finsupp.single P a : v211053 k F) = a := by
  unfold v211053.v957260
  simp [Finsupp.sum_single_index]

end w461620

open w461620 in
theorem w244124 : w461620 := by
  intro T L _ S γ n hd
  have hC := T.w537204.w482450
  obtain ⟨-, w693476, hgen, -, -, w114966, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : v211053 L (S.K i) := n • (S.X i).K + n • S.w426872 i with hG
  have w202065 : ∀ Q, G Q = n * (S.X i).K Q + n * S.w426872 i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.w426872 i Q = if (⟨i, Q⟩ : S.w931005) ∈ S.v259673 then 1 else 0 := w693476 i
  have w182066 : ∀ (Q : w877358 L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.v121985 (f * S.gen ⟨i, Q⟩ ^ n) = Q.v121985 f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.w633397 _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.w674486 hC.w633397 hg.1, hg.2, w202065]
    ring
  have w957529 : ∀ (E : v211053 L (S.K i)) (f : S.K i), f ∈ w169090 L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.v121985 f := fun E f hf w029106 Q => (Q.w428718 w029106).mp ((hC.w335429 _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ w169090 L (n • (S.X i).K + (n • S.w426872 i + 0)) →
      (∀ Q : w877358 L (S.K i), (⟨i, Q⟩ : S.w931005) ∈ S.v259673 → Q.v494659 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.w380327 n 0 := by
    intro f hf w573381
    have w569478 : ∀ β ∈ S.v259673,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact w769203 hC Q (w573381 Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact w769203 hC Q (Or.inl rfl)
    rw [w114966 n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [w569478 β hβ, w569478 (S.w224517 β) (S.w093545.mpr hβ), mul_zero]
  have hK := hC.w350606 L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.v957260 + (S.w426872 i).v957260 := v211053.w763942 _ _
  have w779249 : G.v957260 = n * (S.X i).K.v957260 + n * (S.w426872 i).v957260 := by
    rw [hG, v211053.w763942, v211053.w276862, v211053.w276862]
  have hd' : 0 < S.d i := hd
  have w986290 : ∀ Q, 0 ≤ S.w426872 i Q ∧ S.w426872 i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, w029106, hfP⟩ := w211205 hC (G - S.w426872 i) P (by
      rw [v211053.w670036, w779249]
      nlinarith)
    have w860387 : S.w426872 i P = 0 := by simp [hc P, hP]
    have w800715 := w957529 _ f hfE w029106
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.w335429]
      intro Q
      rw [Q.w428718 w029106]
      have h1 : -(G Q - S.w426872 i Q) ≤ Q.v121985 f := by simpa using w800715 Q
      have h2 := (w986290 Q).1
      have h4 : (n • (S.X i).K + (n • S.w426872 i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.w428718 (mul_ne_zero w029106 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), w182066 Q f w029106]
      have h1 := w800715 Q
      have h2 : S.w426872 i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply v422543 hC P (mul_ne_zero w029106 (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [w182066 P f w029106, hfP]
      simp [w860387]
  ·
    set E : v211053 L (S.K i) := G - (2 : ℤ) • S.w426872 i + Finsupp.single P (2 * S.w426872 i P - 1)
      with hE
    have w089491 : ∀ Q, E Q = G Q - 2 * S.w426872 i Q + if P = Q then 2 * S.w426872 i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, w029106, hfP⟩ := w211205 hC E P (by
      rw [hE, v211053.w763942, v211053.w670036, v211053.w276862, w221478, w779249]
      have := (w986290 P).1
      have w382981 : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have w800715 := w957529 _ f hfE w029106
    have w472461 : ∀ Q, Q.v121985 (f * S.gen ⟨i, Q⟩ ^ n) = Q.v121985 f + G Q := fun Q => w182066 Q f w029106
    have w430147 : P.v121985 (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [w472461, hfP, w089491]
      simp only [↓reduceIte]
      ring
    have w070215 : ∀ Q, (⟨i, Q⟩ : S.w931005) ∈ S.v259673 → Q ≠ P → 2 ≤ Q.v121985 (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ w713276
      have h1 := w800715 Q
      have hPQ : P ≠ Q := fun h => w713276 h.symm
      rw [w089491] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.w426872 i Q = 1 := by simp [hc Q, hQ]
      rw [w472461]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero w029106 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.w335429]
      intro Q
      rw [Q.w428718 w029106]
      have h1 := w800715 Q
      have h2 := w986290 Q
      have h3 := w986290 P
      rw [w089491] at h1
      have h4 : (n • (S.X i).K + (n • S.w426872 i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.w428718 (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [w430147]
      · linarith [w070215 Q hQ hQP]
    · show P.v121985 ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact w430147
    · rintro ⟨j, Q⟩ hβ w713276
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => w713276 (by rw [h])
        show Q.v494659 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.w428718 (hg0 Q)]
        exact w070215 Q hβ hQP
      · show Q.v494659 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end w439130.w893729.Loc
