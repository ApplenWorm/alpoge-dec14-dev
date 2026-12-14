import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w479430

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w490782 {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (φ : w877358 k K → ℤ)
    (D : v211053 k K) (h : ∀ P, φ P = D P) : v211053.v588356 φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [v211053.w436091 _ hfin]

theorem w119695 (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have w462571 : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have w176754 : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, w462571 a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), w462571 a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      w176754 _ hj0, ih hs]

variable {S : w753444 L}

def v236714 (M : w289150 Ω F S) (β : S.w931005) (x : w877358 Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def w101469 (M : w289150 Ω F S) (E : v211053 Ω F) (β : S.w931005) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), v236714 M β x ^ (-E x)

variable [w030724 Ω F] {t : Ω} {b : w267866 L t} {M : w289150 Ω F S}

theorem w881154 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (hM : w690427 b.1 M) :
    w076709 M (M.gen X)⁻¹ ∧ w157548 M (M.gen X)⁻¹ = X.K ∧
      ∀ i, w246623 M (M.gen X)⁻¹ i = S.d i ∧ w422934 M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.w482450
  have hG := k.loc.w083519 L Ω F t hB X b S M hM
  have hO := k.loc.w140320 L Ω F t hB X b S M hM
  have w988464 := k.loc.skel L S
  have hK := k.v508934 hB hM
  have hV := hM.tow398337
  have w441784 : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have w713276 : ∀ i, Nonempty (w877358 L (S.K i)) := fun i => by
    have := hC.w807625 L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.w931005, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold w289150.w393737 at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have w111912 : ∀ β : S.w931005, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have w480907 : w076709 M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (w111912 ⟨i, P⟩).trans (w111912 ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.v259673
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.w766522 hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.w104225.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.w766522 hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.w926864 hC.w633397 (hg0 _), (hG (M.sp x)).1 x (M.w827493 x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨w480907, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold w157548
    refine w490782 _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.w926864 hC.w633397 (hg0 _), (hG (M.sp x)).1 x (M.w827493 x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (w441784 i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.w978195 hc.le).mp hc
    have e : w203214 M (M.gen X)⁻¹ i =
        (S.X i).K + S.w426872 i - v964276 L (M.red i (c • X.D (M.z i))) := by
      unfold w203214
      refine w490782 _ _ fun P => ?_
      have h1 := hK.w681958 (⟨i, P⟩ : S.w931005) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.w461952 _ 1 one_ne_zero] at h1
      have h2 := hK.w681958 (⟨i, P⟩ : S.w931005) _ _ (hg0 ⟨i, P⟩) (w441784 i)
      have h3 := hK.w697669 (⟨i, P⟩ : S.w931005) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.w697669 (⟨i, P⟩ : S.w931005) _ c hc
      have hrf : M.w785338 X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold w289150.w785338
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.w978195 (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := w988464.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.v121985 (M.w785338 X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.w620740 hC.w633397 hn1 hsk.1] at h5
      have w914312 : P.v121985 (S.gen ⟨i, P⟩) = (S.X i).K P + S.w426872 i P := hsk.2
      change M.v276258 Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.v121985 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.v276258 Ω ⟨i, P⟩ (X.D (M.z i)) = P.v121985 (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        v432712 hC.w907986 hr0]
      omega
    unfold w246623 w753444.d
    rw [e, v211053.w670036, hC.w962636 L (S.K i) _ hr0, sub_zero]
  · have := w713276 i
    have e : (fun P : w877358 L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => w111912 ⟨i, P⟩
    unfold w422934
    rw [e]
    exact ciSup_const

theorem w251543 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (hM : w690427 b.1 M) (E : v211053 Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.v259673) : ∃ G, w076709 M G ∧ w157548 M G = E ∧
      w203214 M G = M.push E ∧ (∀ i, w422934 M G i = 1) ∧ ∀ β ∈ S.v259673, G β = 1 := by
  have hC := k.w482450
  have hK := k.v508934 hB hM
  have hV := hM.tow398337
  have w734129 := k.loc.coord L Ω F t hB X b S M hM
  have w713276 : ∀ i, Nonempty (w877358 L (S.K i)) := fun i => by
    have := hC.w807625 L (S.K i)
    infer_instance
  have w037686 : ∀ β x, M.Over x β → x.v121985 (v236714 M β x) = 1 := fun β x hx => ((w734129 β).1 x hx).2
  have w029106 : ∀ β x, M.Over x β → v236714 M β x ≠ 0 := fun β x hx h => by
    have := w037686 β x hx
    rw [h, w877358.v511322] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (v236714 M β x) = 1 := fun β x hx => by
    unfold v236714
    rw [Valuation.map_sub_eq_of_lt_left, (w734129 β).2.2.1]
    rw [hV.ext, (w734129 β).2.2.1]
    exact ((w734129 β).1 x hx).1.1
  have w616757 : ∀ β x, M.Over x β → M.v276258 Ω β (v236714 M β x) = 1 := fun β x hx => by
    rw [hK.w697669 β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (w734129 β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((w734129 β).1 x hx).1.1
    unfold v236714
    rw [hV.w286203 hp.le hc.le, (hV.w156057 _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have w374639 : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.v121985 (v236714 M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((w734129 β).2.1 _ ((w734129 β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have w474137 : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : v236714 M β x = v236714 M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold v236714
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr w474137
    have hc0 := hC.w041664 Ω F y _ w474137
    rw [e, y.w108005 hC (w029106 β y hy) hc (by rw [w037686 β y hy, hc0]; norm_num),
      w037686 β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have w055743 : ∀ β, w101469 M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (w029106 β x (hmem β x hx))
  have hbv : ∀ β : S.w931005, M.v β.1 (w101469 M E β) = 1 := fun β => by
    unfold w101469
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have w018832 : ∀ β ∈ S.v259673, w101469 M E β = 1 := fun β hβ => by
    unfold w101469
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have w274974 : ∀ β, w101469 M E (S.w224517 β) = w101469 M E β := fun β => by
    by_cases hn : β ∈ S.v259673
    · rw [w018832 β hn, w018832 _ (S.w093545.mpr hn)]
    · rw [S.w104225.mp hn]
  have w476445 : ∀ y : w877358 Ω F, y.v121985 (w101469 M E (M.sp y)) = -E y := fun y => by
    unfold w101469
    rw [w119695 y.v121985 (fun a a' ha ha' => hC.w633397 Ω F y a a' ha ha') (y.v976526 hC.w633397)
      _ _ _ fun x hx => w029106 _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [w037686 _ y (M.w827493 y), mul_one]
    · intro x hx hxy
      rw [w374639 _ x y (hmem _ x hx) (M.w827493 y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have w623023 : ∀ β : S.w931005, M.v276258 Ω β (w101469 M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.v276258 Ω β 1 = 0 := by simpa using hK.w461952 β 1 one_ne_zero
    unfold w101469
    rw [w119695 (M.v276258 Ω β) (hK.w681958 β) h1 _ _ _ fun x hx => w029106 _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [w616757 β x (hmem β x hx), mul_one]
  refine ⟨w101469 M E, ⟨w055743, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, w018832⟩
  · rw [w274974, div_self (w055743 β)]
    have := M.w766522 hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [w476445, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold w157548
    exact w490782 _ _ fun x => by rw [w476445, neg_neg]
  · funext i
    unfold w203214 w289150.push
    congr 1
    funext P
    rw [w623023, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := w713276 i
    unfold w422934
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (w101469 M E ⟨i, P⟩) = 1)).trans ciSup_const

end w479430

theorem w479430 : w680916 := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨w479430.w881154 k hB X hM, fun E hE => w479430.w251543 k hB X hM E hE⟩

end w439130.w893729.v084879
