import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace v722125

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : w753444 L} {M : w289150 Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem w924437 {i : S.ι} {β : S.w931005} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem w176540 (hV : w398337 b M.tow815563) {i : S.ι} {β : S.w931005}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.w574632 i _ _ ((w924437 h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [w030724 Ω F]

theorem comp (hC : w325526) (hsk : w784177) (hM : w887255 X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.w931005, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.w224517 β).1 (M.gen X β * X.D (M.z (S.w224517 β).1)) = 1 ∧
      β.2.v121985 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.w931005, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.w224517 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.v494659 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : w877358 L (S.K i), (⟨i, P⟩ : S.w931005) ∈ S.v259673 →
      M.v (S.w224517 ⟨i, P⟩).1 (g * X.D (M.z (S.w224517 ⟨i, P⟩).1)) = 1 := by
  have hV := hM.tow398337
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.w978195 (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.w426872 i).v957260 := rfl
  have loc : ∀ P : w877358 L (S.K i), ∃ a ∈ M.v129527 ⟨i, P⟩,
      M.v (S.w224517 ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.v494659 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (w924437 e1 g).trans_le (hg1 i)
    have w163131 : M.v (S.w224517 ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (w924437 e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.v129527 ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le w163131 h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have w418967 : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.w511416 ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [w418967]
      exact w176540 hV e1 (hg1 i)
  have hρ : ∀ P : w877358 L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.v121985 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.w426872 i) P := by
    intro P
    obtain ⟨e1, -, w694113⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.w978195 e1.le).1 e1
    refine ⟨h0, ?_⟩
    have w447797 : P.v121985 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := w694113
    have s1' : P.v121985 (S.gen ⟨i, P⟩) = (S.X i).K P + S.w426872 i P := s1
    rw [P.w620740 hC.w633397 h0 s0] at w447797
    rw [Finsupp.add_apply]
    omega
  have w472461 : ∀ P : w877358 L (S.K i), ((S.X i).K + S.w426872 i) P ≤ P.v121985 (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, w112245, hm⟩ := loc P
    obtain ⟨h0, w026508⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.w633397 L (S.K i) P _ _ ha0 h0, w026508]
    have := (P.w428718 ha0).1 w112245
    omega
  have w257914 : ∀ D : v211053 L (S.K i), (∀ P, -(D P) ≤ P.v121985 (M.red i (g * X.D (M.z i)))) → 0 ≤ D.v957260 := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ w169090 L D :=
      (hC.w335429 L (S.K i) D _).2 fun P => (P.w428718 hr0).2 (hD P)
    rw [hC.w171880 L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := w257914 (-((S.X i).K + S.w426872 i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact w472461 P
    rw [v211053.w354840, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, w112245, hm⟩ := loc P
    obtain ⟨h0, w026508⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.v121985 (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.w426872 i) P := by
      refine le_antisymm ?_ (w472461 P)
      by_contra hgt
      have h := w257914 (-((S.X i).K + S.w426872 i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := w472461 Q
          omega
      have h1 : v211053.v957260 (Finsupp.single P (1 : ℤ) : v211053 L (S.K i)) = 1 := by
        simp [v211053.v957260]
      rw [v211053.w670036, v211053.w354840, ← hdi, h1] at h
      have := hd i
      omega
    have w459547 : P.v121985 (M.red i a) = 0 := by
      rw [← hm, hC.w633397 L (S.K i) P _ _ ha0 h0, w026508] at hex
      omega
    have w107972 : P.val (M.red i a) ≠ 0 := (P.v385516 hC ha0 w112245).2 w459547
    have w339905 := hM.w901253 hb ha
    have hj0 : M.red (S.w224517 ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply w107972
      rw [h] at w339905
      exact w339905.trans (((S.w224517 ⟨i, P⟩).2.v089108 hC (w877358.w919951 _ 0)).2
        (w877358.w919951 _ 1))
    have w361038 : M.v (S.w224517 ⟨i, P⟩).1 a = 1 := (hV.w978195 ha.2.2).2 hj0
    rw [← w924437 (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, w361038]; exact hlt), w361038]

theorem v044035 (hC : w325526) (hsk : w784177) (hM : w887255 X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.w931005, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.w224517 β).1 (M.gen X β * X.D (M.z (S.w224517 β).1)) = 1 ∧
      β.2.v121985 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.w591428) (w795580 : ∑ i, S.d i = 2 * (w236986 Ω F : ℤ) - 2)
    (hg : 2 ≤ w236986 Ω F) {f : F}
    (hf : ∀ β : S.w931005, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.w224517 β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.v494659 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, w802658⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have w619423 : 1 < b c := hc ▸ lt_of_lt_of_le hlt (w802658 i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans w619423).ne'
  have w173606 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [w173606, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact w802658 j (Finset.mem_univ _)
  have w934268 : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [w173606, hc, inv_mul_cancel₀ hbc]
  have w740289 : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ w619423
  have hH : ∀ β : S.w931005, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.w224517 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.v494659 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact w740289 _ _ h1
    · rw [mul_div_assoc]
      exact w740289 _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.w058150 hC.w633397 (y.w133803 hC.w041664 c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, w934268⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.w931005) ∈ S.v259673
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.w104225.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end v722125

theorem w113082 : w008567 := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.w931005, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.w224517 β).1 (M.gen X β * X.D (M.z (S.w224517 β).1)) = 1 ∧
      β.2.v121985 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, w694113⟩ := (K.form.w382262 L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [w289150.w393737, w289150.w785338, zpow_neg_one, div_inv_eq_mul] at e1 e2 w694113
    exact ⟨e1, e2, w694113⟩
  have hm := v722125.v044035 K.w482450 K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (v722125.w924437 (hF β).1 f).trans_le (hm β.1)

end w439130.w893729.v024315
