import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w181940

open Module w902588
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w143934 {ι : Type} [Fintype ι] (s : ι → F) (D : v211053 Ω F)
    (w112245 : ∀ (P : w877358 Ω F) i, P.v494659 (-(D P)) (s i))
    (hex : ∀ P : w877358 Ω F, ∃ i, s i ≠ 0 ∧ P.v121985 (s i) ≤ -(D P)) : w574403 Ω s = D := by
  have w800715 : ∀ P : w877358 Ω F, low s P = -(D P) := by
    intro P
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hle⟩ := hex P
      rcases w112245 P i with h | h
      · exact absurd h hi
      · exact ⟨i, hi, le_antisymm hle h⟩
    · rintro m ⟨i, hi, rfl⟩
      rcases w112245 P i with h | h
      · exact absurd h hi
      · exact h
  have w990265 : (fun P => -low s P) = ⇑D := by
    funext P
    rw [w800715 P, neg_neg]
  unfold w574403
  rw [w990265]
  ext P
  exact v211053.w436091 _ (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 hP) P

theorem v323729 (hC : w325526) (P : w877358 Ω F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : P.R.valuation a = P.R.valuation b) : P.v121985 a = P.v121985 b := by
  have h1 := (w530153 hC P hb).1 h.le
  have h2 := (w530153 hC P ha).1 h.ge
  rw [P.w428718 ha] at h1
  rw [P.w428718 hb] at h2
  omega

theorem v818318 (hC : w325526) (P : w877358 Ω F) {ι : Type} (d : Finset ι) (g : ι → F) {w : F}
    (hw : w ≠ 0) (e : ℤ) (hwe : P.v121985 w = 3 * e)
    (h : (d.sup fun i => P.R.valuation (g i)) ^ 3 = P.R.valuation w) :
    (∃ i ∈ d, g i ≠ 0 ∧ P.v121985 (g i) = e) ∧ ∀ i ∈ d, P.v494659 e (g i) := by
  rcases d.eq_empty_or_nonempty with rfl | hd
  · rw [Finset.sup_empty, bot_eq_zero, zero_pow three_ne_zero] at h
    exact absurd ((Valuation.zero_iff _).1 h.symm) hw
  obtain ⟨j, hj, hsup⟩ := d.exists_mem_eq_sup hd fun i => P.R.valuation (g i)
  rw [hsup, ← map_pow] at h
  have hj0 : g j ≠ 0 := by
    intro h0
    rw [h0, zero_pow three_ne_zero, map_zero] at h
    exact hw ((Valuation.zero_iff _).1 h.symm)
  have w472461 := v323729 hC P (pow_ne_zero 3 hj0) hw h
  rw [P.v182947 hC.w633397 hj0, hwe] at w472461
  have w862095 : P.v121985 (g j) = e := by push_cast at w472461; omega
  refine ⟨⟨j, hj, hj0, w862095⟩, fun i hi => ?_⟩
  have hle : P.R.valuation (g i) ≤ P.R.valuation (g j) :=
    hsup ▸ Finset.le_sup (f := fun i => P.R.valuation (g i)) hi
  rw [← w862095]
  exact (w530153 hC P hj0).1 hle

theorem w002935 (hC : w325526) {ι : Type} (s : ι → F) (d : Finset ι) (m : ℤ) (K : v211053 Ω F)
    (hP : ∀ P : w877358 Ω F, (∃ i ∈ d, s i ≠ 0 ∧ P.v121985 (s i) = -(m * K P)) ∧ ∀ i ∈ d, P.v494659 (-(m * K P)) (s i)) :
    ((fun i : d => s i.1) ≠ 0 ∧ w574403 Ω (fun i : d => s i.1) = m • K) ∧ ∀ i ∈ d, s i ∈ w169090 Ω (m • K + 0) := by
  have : Infinite (w877358 Ω F) := hC.w807625 Ω F
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (w877358 Ω F))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi, w802658, -⟩ := (hP P₀).1
    intro h
    exact w802658 (congrFun h ⟨i, hi⟩)
  · apply w143934
    · intro P i
      simpa using (hP P).2 i.1 i.2
    · intro P
      obtain ⟨i, hi, w802658, w152338⟩ := (hP P).1
      exact ⟨⟨i, hi⟩, w802658, by simp [w152338]⟩
  · intro i hi
    rw [hC.w335429]
    intro P
    simpa using (hP P).2 i hi

theorem v004010 {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : w267866 L t) :
    ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
  have key : ∀ a : Ω, w553964 (b.1 a) ≠ 0 → ∃ u : Ω, u ≠ 0 ∧ b.1 u < 1 := by
    intro a ha
    have h0 : b.1 a ≠ 0 := fun h => ha (by simp [h, w553964])
    have h1 : b.1 a ≠ 1 := fun h => ha (by simp [h, w553964])
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨a, ha0, h⟩
    · exact ⟨a⁻¹, inv_ne_zero ha0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · exact key t (by rw [h]; norm_num)
  · exact key _ (by rw [h]; norm_num)

omit [w030724 Ω F] in
theorem v720589 (X : Frame Ω F) (n : ℤ) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (b : w267866 L t)
    (q : F) : ∃ c : Ω, c ≠ 0 ∧ w460837 X n b.1 (c • q) ≤ 1 := by
  obtain ⟨u, hu0, hu1⟩ := v004010 b
  by_cases hB : BddAbove {s | ∃ w z, w549286 b.1 w z ∧ s = w (q / X.D z ^ n)}
  · obtain ⟨M, hM⟩ := hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < (M + 1)⁻¹ by positivity) hu1
    refine ⟨u ^ N, pow_ne_zero N hu0, ?_⟩
    unfold w460837
    apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    have hx : w (q / X.D z ^ n) ≤ M := hM ⟨w, z, hw, rfl⟩
    rw [Algebra.smul_def, mul_div_assoc, map_mul, (hw (u ^ N)).1, map_pow]
    calc b.1 u ^ N * w (q / X.D z ^ n) ≤ (M + 1)⁻¹ * M := mul_le_mul' hN.le hx
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        simp
  · refine ⟨1, one_ne_zero, ?_⟩
    unfold w460837
    simp only [one_smul]
    rw [csSup_of_not_bddAbove hB, csSup_empty]
    exact zero_le
theorem w508988 (k : w032377) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (hb : v696127 L t)
    (hg : 2 ≤ w236986 Ω F) (X : Frame Ω F) (l : Finset F) (m : ℕ) (hl : w714403 L t X l m) (P : w877358 Ω F) :
    (∃ q ∈ l, q ≠ 0 ∧ P.v121985 q = -(3 * X.K P)) ∧ ∀ q ∈ l, P.v494659 (-(3 * X.K P)) q := by
  have hC := k.w482450
  obtain ⟨b, -⟩ := w386809 k hb (p := fun _ => True) ⟨1, one_ne_zero, fun _ _ => trivial⟩
  have hE : ∀ Q : w877358 Ω F, ((3 : ℤ) • X.K + 0) Q = 3 * X.K Q := fun Q => by simp
  have w112245 : ∀ q ∈ l, P.v494659 (-(3 * X.K P)) q := by
    intro q hq
    have h := (hC.w335429 Ω F _ q).1 ((hl b).1 q hq).1 P
    rwa [hE] at h
  refine ⟨?_, w112245⟩
  set E : v211053 Ω F := (3 : ℤ) • X.K + 0 with w730890
  have w795580 : 2 * (w236986 Ω F : ℤ) ≤ E.v957260 := by
    have hK := hC.w350606 Ω F X
    have h0 : (0 : v211053 Ω F).v957260 = 0 := by simp [v211053.v957260]
    rw [w730890, v211053.w763942, v211053.w276862, hK, h0]
    have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
    omega
  have hnb := hC.w905596 Ω F E P w795580
  have hle : E - Finsupp.single P 1 ≤ E := fun Q => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have w713276 : w169090 Ω (E - Finsupp.single P 1) ≠ w169090 Ω E := fun h => by
    rw [h] at hnb
    omega
  obtain ⟨v, w357609, w940719⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (w916034 hC.w335429 hle) w713276)
  have w994271 : ¬ P.v494659 (-(E P) + 1) v := by
    intro h
    apply w940719
    rw [hC.w335429]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have : (E - Finsupp.single Q 1 : v211053 Ω F) Q = E Q - 1 := by simp
      rw [this]
      convert h using 1
      ring
    · have : (E - Finsupp.single P 1 : v211053 Ω F) Q = E Q := by simp [hQ]
      rw [this]
      exact (hC.w335429 Ω F E v).1 w357609 Q
  have w961853 : v ≠ 0 := fun h => w994271 (Or.inl h)
  have w880036 : P.v121985 v ≤ -(E P) := by
    rw [P.w428718 w961853] at w994271
    omega
  obtain ⟨c, hc0, w621878⟩ := v720589 X 3 b v
  have w144612 : c • v ∈ X.R 3 0 := Submodule.smul_mem _ c w357609
  obtain ⟨w729349, -, hsum⟩ := (hl b).2 (c • v) w144612 (w621878.trans (one_le_pow₀ (le_max_left _ _)))
  by_contra hno
  simp only [not_exists, not_and] at hno
  have w264725 : ∀ q ∈ l, P.v494659 (-(3 * X.K P) + 1) (w729349 q • q) := by
    intro q hq
    have w094685 : P.v494659 (-(3 * X.K P) + 1) q := by
      by_cases w190203 : q = 0
      · exact Or.inl w190203
      · have h1 := w112245 q hq
        rw [P.w428718 w190203] at h1 ⊢
        have h2 := hno q hq w190203
        omega
    rw [Algebra.smul_def]
    simpa using P.w058150 hC.w633397 (P.w133803 hC.w041664 (w729349 q)) w094685
  have hs := P.w479887 hC.w252861 l _ _ w264725
  rw [← hsum, Algebra.smul_def, P.w428718 (mul_ne_zero ((map_ne_zero _).2 hc0) w961853),
    P.w107207 hC.w633397 hC.w041664 hc0] at hs
  rw [hE] at w880036
  omega

end w439130.w893729.v024315.w181940

namespace w439130.w893729.v024315

open w902588 w181940

theorem w338555 : w175015 := by
  unfold w175015 w181940 w065363
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE
  have hC := k.w482450
  have hcan := w508988 k hb hg E.X E.l E.k hE.can
  obtain ⟨hl, -⟩ := w002935 hC (fun q : F => q) E.l 3 E.X.K fun P => by simpa using hcan P
  refine ⟨hl, fun n d hA => ?_⟩
  have w225198 : ∀ P : w877358 Ω F,
      ((∃ i ∈ d, i.s ≠ 0 ∧ P.v121985 i.s = -(n * E.X.K P)) ∧ ∀ i ∈ d, P.v494659 (-(n * E.X.K P)) i.s) ∧
      ((∃ i ∈ d, i.g.2 ≠ 0 ∧ P.v121985 i.g.2 = -((n + 1 : ℤ) * E.X.K P)) ∧
        ∀ i ∈ d, P.v494659 (-((n + 1 : ℤ) * E.X.K P)) i.g.2) := by
    intro P
    obtain ⟨⟨q, hq, w190203, w884245⟩, w112245⟩ := hcan P
    have hsup : E.l.sup P.R.valuation = P.R.valuation q :=
      le_antisymm (Finset.sup_le fun q' hq' => (w530153 hC P w190203).2 (by rw [w884245]; exact w112245 q' hq'))
        (Finset.le_sup (f := P.R.valuation) hq)
    obtain ⟨w905690, hsg, -⟩ := hA.sec P.R P.w329091
    rw [hsup, ← map_pow] at w905690 hsg
    refine ⟨v818318 hC P d w702225.s (pow_ne_zero n w190203) _ ?_ w905690,
      v818318 hC P d (fun i => i.g.2) (pow_ne_zero (n + 1) w190203) _ ?_ hsg⟩
    · rw [P.v182947 hC.w633397 w190203, w884245]
      ring
    · rw [P.v182947 hC.w633397 w190203, w884245]
      push_cast
      ring
  obtain ⟨hs1, w344415⟩ := w002935 hC w702225.s d n E.X.K fun P => (w225198 P).1
  obtain ⟨hg1, hg2⟩ := w002935 hC (fun i => i.g.2) d (n + 1) E.X.K fun P => (w225198 P).2
  exact ⟨hs1, hg1, fun i hi => ⟨w344415 i hi, hg2 i hi⟩⟩

end w439130.w893729.v024315
