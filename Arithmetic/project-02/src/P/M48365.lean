import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical


namespace w743105

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]

omit [w030724 Ω F] in
theorem w738735 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem w199201 (hC : w325526) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.w438562 Ω F X.x (w738735 X)).1
  exact (Module.finrank_pos).ne'

theorem w115383 (hC : w325526) {t : Ω} (ht : t ≠ 0) : w574403 Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have w800715 : ∀ P : w877358 Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.v121985 (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.v976526 hC.w633397
        · simpa using hC.w041664 Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.v976526 hC.w633397⟩
    rw [e, csInf_singleton]
  unfold w574403 v211053.v588356
  simp only [w800715, neg_zero]
  ext P
  split_ifs <;> rfl

theorem w313055 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : w553964 (x ⊔ y) = min (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (w599189 hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (w599189 hy h)]

theorem w925592 {t : Ω} (w544947 : w476863 L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    v114827 (fun b : w267866 L t => w553964 (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → v114827 (fun b : w267866 L t => w553964 (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', w299637]
      exact w702783
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have w671926 : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (w544947.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : w267866 L t => w553964 ((insert x A).sup b.1)) =
          fun b => min (w553964 (b.1 x)) (w553964 (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => w671926 (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact w313055 h1 h2
      rw [e]
      exact w544947.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih w671926)
  have e : (fun b : w267866 L t => w553964 (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => w553964 (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [w030724 Ω F] in
theorem w546268 (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : w460837 X n b q ≤ a) : w460837 X n b (c • q) ≤ b c * a := by
  unfold w460837 at hq ⊢
  have key : ∀ w z, w549286 b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.w567911]
  by_cases w700477 : BddAbove {s | ∃ w z, w549286 b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup w700477 ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, w549286 b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply w700477
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem w070118 (hC : w325526) (X : Frame Ω F) (P : w877358 Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.v494659 0 (q / X.D P.v901826 ^ 3) := by
  have hz := P.w768506 hC.w477299
  have hw := X.w489988 hC.w041664 hC.w348956 hC.w302471 P hz
  have hK := hC.w381394 Ω F X P P.v901826 hz
  by_cases w190203 : q = 0
  · left
    simp [w190203]
  right
  rw [P.w620740 hC.w633397 w190203 (pow_ne_zero 3 hw), P.v182947 hC.w633397 hw]
  have h := (hC.w335429 Ω F (3 • X.K + 0) q).mp hq P
  rw [P.w428718 w190203] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem w172984 (hC : w325526) (P : w877358 Ω F) (z : F) {f : F} (hf : P.v494659 0 f) :
    P.v010477 z 0 f = P.val f := by
  unfold w877358.v010477
  rcases eq_or_ne f 0 with rfl | w029106
  · simp [w877358.v511322, w877358.v706487]
  have ho : 0 ≤ P.v121985 f := (P.w428718 w029106).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.v121985 f) by omega, ↓reduceIte, show (0 - P.v121985 f).toNat = 0 by omega]
    simp [w877358.v706487, ← h]

theorem v082918 (hC : w325526) (P : w877358 Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.v494659 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      (h a (Finset.mem_insert_self a s))
      (P.w479887 hC.w252861 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem v422543 (hC : w325526) (P : w877358 Ω F) {f : F} (hf : f ≠ 0) (h0 : P.v121985 f = 0) :
    P.val f ≠ 0 := by
  intro w573381
  have h := P.w086193 hC.w701526 (Or.inr h0.ge)
  rw [w573381, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem v935271 (hC : w325526) (P : w877358 Ω F) {f : F} (h : 0 < P.v121985 f) : P.val f = 0 :=
  P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem w182241 (k : w032377) (w265582 : w606030) {t : Ω} (ht : v696127 L t) (hg : 2 ≤ w236986 Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : w714403 L t E.X E.l E.k) (P : w877358 Ω F) :
    (E.k : ℝ) ≤ v818239 L (fun q : E.l => q.1) t P := by
  have hC := k.w482450
  have w544947 := k.w453110 ht
  have hz := P.w768506 hC.w477299
  have w333658 := P.w211839 hC.w477299
  have hw := E.X.w489988 hC.w041664 hC.w348956 hC.w302471 P hz
  set w := E.X.D P.v901826 with w032782
  obtain ⟨b₀⟩ := k.w551985 ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have w112245 : ∀ q ∈ E.X.R 3 0, P.v494659 0 (q / w ^ 3) := fun q hq => w070118 hC E.X P hq
  have w472461 : ∀ q : F, q ≠ 0 → P.v121985 (q / w ^ 3) = P.v121985 q - 3 * P.v121985 w := by
    intro q hq
    rw [P.w620740 hC.w633397 hq (pow_ne_zero 3 hw), P.v182947 hC.w633397 hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have w767044 : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : w267866 L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : w267866 L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : v581810.v325187 E.X 3 P.v901826 P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold v581810.v325187
      rw [zpow_ofNat]
      exact w172984 hC P _ (w112245 s₀ hs₀)
    have w107972 : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with w215133
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [w215133]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have w621878 : w460837 E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := w546268 E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨w729349, w173639, hsum⟩ := (hc b).2 (c • s₀) hcs w621878
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526
        (P.w133803 hC.w041664 c) (w112245 s₀ hs₀), P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, w729349 q * P.val (q / w ^ 3) := by
      have w220495 : ∀ q ∈ E.l, P.v494659 0 (w729349 q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.w058150 hC.w633397 (P.w133803 hC.w041664 (w729349 q)) (w112245 q (hR q hq))
      rw [hsum, Finset.sum_div, v082918 hC P _ _ w220495]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526
        (P.w133803 hC.w041664 _) (w112245 q (hR q hq)), P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, w107972]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (w729349 q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (w173639 q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have w800715 : low (fun q : E.l => q.1) P = 3 * P.v121985 w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have w573381 : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have w135205 : P.val (0 : F) = 0 := by simpa using P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0
    have w190203 : q.1 ≠ 0 := fun e => w573381 (by rw [e, zero_div, w135205])
    have w094685 : P.v121985 q.1 = 3 * P.v121985 w := by
      have h0 : 0 ≤ P.v121985 (q.1 / w ^ 3) :=
        (P.w428718 (div_ne_zero w190203 (pow_ne_zero 3 hw))).mp (w112245 q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.v121985 (q.1 / w ^ 3) := fun h1 => w573381 (v935271 hC P h1)
      have := w472461 q.1 w190203
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, w190203, w094685⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.v121985 (i.1 / w ^ 3) :=
      (P.w428718 (div_ne_zero hi (pow_ne_zero 3 hw))).mp (w112245 i.1 (hR i.1 i.2))
    have := w472461 i.1 hi
    omega
  set v := P.v901826 ^ low (fun q : E.l => q.1) P / w ^ 3 with w895335
  have w961853 : v ≠ 0 := div_ne_zero (zpow_ne_zero _ w333658) (pow_ne_zero 3 hw)
  have w880036 : P.v121985 v = 0 := by
    rw [w895335, P.w620740 hC.w633397 (zpow_ne_zero _ w333658) (pow_ne_zero 3 hw), P.w674486 hC.w633397 w333658,
      P.v182947 hC.w633397 hw, hz, w800715]
    push_cast
    ring
  have w813624 : P.val v ≠ 0 := v422543 hC P w961853 w880036
  have w649985 : ∀ b : w267866 L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      v807956 (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have w423175 : P.v494659 0 (q.1 / P.v901826 ^ low (fun q : E.l => q.1) P) := by
      by_cases w190203 : q.1 = 0
      · left
        simp [w190203]
      right
      have h0 : 0 ≤ P.v121985 (q.1 / w ^ 3) :=
        (P.w428718 (div_ne_zero w190203 (pow_ne_zero 3 hw))).mp (w112245 q.1 (hR q.1 q.2))
      rw [P.w620740 hC.w633397 w190203 (zpow_ne_zero _ w333658), P.w674486 hC.w633397 w333658, hz, w800715]
      have := w472461 q.1 w190203
      omega
    have e : q.1 / w ^ 3 = q.1 / P.v901826 ^ low (fun q : E.l => q.1) P * v := by
      rw [w895335]
      field_simp
    rw [e, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 w423175 (Or.inr w880036.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.v901826 ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have w831177 : ∀ b : w267866 L t, w553964 (v807956 (fun q : E.l => q.1) P b.1) + w553964 (b.1 (P.val v)) ≤
      E.k * w553964 (max 1 (b.1 t)) - 3 * w553964 (μ b) := by
    intro b
    have h1 := w599189 (hpos b) (w649985 b)
    have w713276 : v807956 (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (w649985 b)).ne'
    rw [w309752 (left_ne_zero_of_mul w713276) (right_ne_zero_of_mul w713276),
      w309752 (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), w814998, w814998, w012748] at h1
    push_cast at h1
    linarith
  have hA : v114827 (fun b : w267866 L t => w553964 (v807956 (fun q : E.l => q.1) P b.1)) := w925592 w544947 _
  obtain ⟨hB, w536209⟩ := w544947.product _ w813624
  obtain ⟨hT, hTm, -⟩ := w265582.w607319 L Ω t ht
  have hT' : v114827 ((E.k : ℝ) • fun b : w267866 L t => w553964 (max 1 (b.1 t))) :=
    w544947.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : v114827 ((3 : ℝ) • fun b : w267866 L t => w553964 (μ b)) :=
    w544947.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := w544947.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := w544947.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := w544947.w327158.mono w544947.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using w831177 b
  have e1 := w544947.w327158.add _ _ hA hB
  have e2 := w544947.w327158.v121055 w544947.both hT' hμ'
  have w694113 := w544947.w327158.smul (E.k : ℝ) _ hT
  have w033666 := w544947.w327158.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, w694113, w033666, hTm, w536209] at hmono
  unfold v818239
  nlinarith

end w743105

open w743105 in
theorem w744437 : w151653 := by
  intro k w265582 hH
  unfold w743105 w510811 w065363
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨w308160, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have w846707 : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have w005232 : v500975 (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = v892529 K t := by
    unfold v892529
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have w423081 := (hB.w482450 F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [w005232, w115383 k.w482450 w846707, v211053.v957260] at w423081
  have hff : B (v892529 K t) (v892529 K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast w199201 k.w482450 E.X
    simpa [h0] using w423081
  have hon := hB.w482450 F E.X.x rfl E.l (fun q : E.l => q.1) w308160
  have w745081 : ∀ D, B (w809109 t K E) D = (1 / 3 : ℝ) * (B (v500975 (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (v892529 K t) D) := by
    intro D
    simp only [w809109, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.w446660 (E.k : ℝ) (w182241 k w265582 ht hg E hE.can) D hD
    rw [w745081]
    linarith
  · rw [hB.symm, w745081, hB.symm (v892529 K t) (v892529 K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, v211053.w276862, k.w482450.w350606 Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end w439130.w893729.v024315
