import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.w481257

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : w753444 L}
  (X : Frame Ω F) (M : w289150 Ω F S)

def w148658 (β : S.w931005) : F := M.gen X β / (M.par β * (M.par β - M.par (S.w224517 β)))

def w039897 (D : Finset (w877358 Ω F)) (cs : w877358 Ω F → Ω) (β : S.w931005) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def w061942 {ρ : ℕ} (P : Finset S.w931005) (io : S.w931005 → Fin ρ) (D : Finset (w877358 Ω F))
    (cs : Fin ρ → w877358 Ω F → Ω) (β : S.w931005) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β then w148658 X M β else 0) + w039897 X M D (cs j) β

theorem w525854 {D : Finset (w877358 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.v259673) (cs : w877358 Ω F → Ω)
    {β : S.w931005} (hβ : β ∈ S.v259673) : w039897 X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem w129542 {D : Finset (w877358 Ω F)} (hinj : Set.InjOn M.sp D) (cs : w877358 Ω F → Ω)
    {y : w877358 Ω F} (hy : y ∈ D) : w039897 X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold w039897
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' w713276
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) w713276

theorem w384180 {β : S.w931005} (hg : M.gen X (S.w224517 β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.w224517 β) ≠ 0) (hxy : M.par β - M.par (S.w224517 β) ≠ 0) :
    w148658 X M (S.w224517 β) = w148658 X M β + M.gen X β / (M.par β * M.par (S.w224517 β)) := by
  unfold w148658
  rw [S.w460929, hg]
  have hyx : M.par (S.w224517 β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem w760752 {ρ : ℕ} {P : Finset S.w931005} (hsub : P ⊆ S.v259673) {io : S.w931005 → Fin ρ}
    (w152338 : ∀ β, io (S.w224517 β) = io β) {D : Finset (w877358 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.v259673)
    (cs : Fin ρ → w877358 Ω F → Ω)
    (hn : ∀ β ∈ S.v259673, M.gen X (S.w224517 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.w224517 β) ≠ 0 ∧
      M.par β - M.par (S.w224517 β) ≠ 0) (β : S.w931005) (j : Fin ρ) :
    w061942 X M P io D cs (S.w224517 β) j = w061942 X M P io D cs β j +
      if (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.w224517 β)) else 0 := by
  by_cases hβ : β ∈ S.v259673
  · have hβ' : S.w224517 β ∈ S.v259673 := S.w093545.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P) ∧ j = io (S.w224517 β)) ↔
        ((β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β) := by
      rw [S.w460929, w152338, or_comm]
    unfold w061942
    rw [w525854 X M hD _ hβ, w525854 X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, w384180 X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.w224517 β = β := S.w104225.1 hβ
    have h : ¬((β ∈ P ∨ S.w224517 β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem w263208 {β : S.w931005} (h : M.w393737 X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [w289150.w393737, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure w872074 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : w289150 Ω F S) : Prop where
  w083519 : ∀ β x, M.Over x β → x.v121985 (M.gen X β) = X.K x
  w704880 : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.v259673, ∀ x, M.Over x β → x.v121985 (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.v121985 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.v259673, M.gen X (S.w224517 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.w224517 β) ≠ 0 ∧
    M.par β - M.par (S.w224517 β) ≠ 0
  w265055 : ∀ β, M.par β ∈ M.v129527 β
  w019179 : ∀ β, M.v β.1 (M.par β) = 1
  w945417 : ∀ β ∈ S.v259673, M.v β.1 (M.par (S.w224517 β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem v075138 [Algebra L Ω] [w030724 Ω F] (k : w032377) {t : Ω} (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t)
    (M : w289150 Ω F S) (hM : w887255 X b.1 M) : w872074 X b.1 M := by
  have hpre := hM.pre
  have w438842 := k.loc.w083519 L Ω F t hB X b S M hpre
  have w893892 := k.loc.coord L Ω F t hB X b S M hpre
  have w925635 : ∀ β ∈ S.v259673, M.par β * M.par (S.w224517 β) ≠ 0 ∧ M.v β.1 (M.par (S.w224517 β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.w224517 β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(w893892 β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (w438842 β).1 x hx, fun β => w263208 X M (w438842 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((w893892 β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (w893892 β).2.2.1,
    fun β hβ => (w925635 β hβ).2, fun β x hx => ((w893892 β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (w893892 β).2.1 _ ((w893892 β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := w925635 β hβ
    refine ⟨(k.loc.w140320 L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (w893892 β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [w030724 Ω F]

theorem w836109 (hC : w325526) {b : Valuation Ω ℝ≥0} (hF : w872074 X b M) {ρ : ℕ} {P : Finset S.w931005} (hsub : P ⊆ S.v259673)
    {io : S.w931005 → Fin ρ} {D : Finset (w877358 Ω F)} (cs : Fin ρ → w877358 Ω F → Ω) {Y Y' : S.w931005 → w877358 Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.v121985 (M.par β - M.par (S.w224517 β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : w877358 Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.v494659 (X.K x) (w061942 X M P io D cs (M.sp x) j) := by
  have hM := hC.w633397
  refine hC.w252861 Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.v259673 := h.1.elim (fun h => hsub h) fun h => S.w093545.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.v121985 (M.par (M.sp x) - M.par (S.w224517 (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.w827493 x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.w224517 (M.sp x)) =
              -(M.par (S.w224517 (M.sp x)) - M.par (S.w224517 (S.w224517 (M.sp x)))) := by
            rw [S.w460929]
            ring
          rw [e, x.v755959 hM, hY _ h1 x (M.w506214.2 (M.w827493 x)),
            ite_eq_right (by simpa using hx _ h1)]
      have w713276 : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.w224517 (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [w148658, x.w428718 (div_ne_zero (hF.w704880 _) w713276), x.w620740 hM (hF.w704880 _) w713276,
        hM Ω F x _ _ hpx hxy, hF.w083519 _ x (M.w827493 x), hF.clear _ hβ x (M.w827493 x), hd]
      simp
    · exact x.w919951 _
  · refine x.w479887 hC.w252861 _ _ _ fun y hy => ?_
    obtain ⟨w492350, w217862⟩ := Finset.mem_filter.1 hy
    have w330382 : M.Over y (M.sp x) := by
      rw [← w217862]
      exact M.w827493 y
    have w713276 : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.w827493 x) w330382 (sub_eq_zero.1 e)]
      exact w492350)
    have w337609 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.w041664 Ω F x _ w713276
    have hz : x.v121985 (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [w337609, x.w762136 hC ((map_ne_zero _).2 w713276) (by rw [hc0, hF.coord _ x (M.w827493 x)]; norm_num),
        hc0]
    by_cases w333658 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [w333658, div_zero, mul_zero]
      exact x.w919951 _
    have h2 : x.v494659 (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.w428718 (div_ne_zero (hF.w704880 _) w333658), x.w620740 hM (hF.w704880 _) w333658, hF.w083519 _ x (M.w827493 x),
        hz, sub_zero]
    simpa using x.w058150 hM (x.w133803 hC.w041664 (cs j y)) h2

theorem w162152 (hC : w325526) {b : Valuation Ω ℝ≥0} (hF : w872074 X b M) {ρ : ℕ} {P : Finset S.w931005} (hsub : P ⊆ S.v259673)
    {io : S.w931005 → Fin ρ} {D : Finset (w877358 Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.v259673) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → w877358 Ω F → Ω) {y : w877358 Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.v494659 (-(2 * X.K y)) q) :
    X.v163401 y (w061942 X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.w633397
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.w224517 (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.w104225.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold w061942
  rw [ite_eq_right hc, zero_add, w129542 X M hinj _ hy, mul_assoc,
    (hC.w848692 Ω F X y _ 0 (cs j y)).2]
  congr 1
  have w922698 := hF.coord _ y (M.w827493 y)
  have w333658 : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.v511322] at w922698
    exact zero_ne_one w922698
  have h1 : y.v494659 (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.w428718 (div_ne_zero (hF.w704880 _) w333658), y.w620740 hM (hF.w704880 _) w333658, hF.w083519 _ y (M.w827493 y), w922698]
  rw [hC.w359461 Ω F X y _ _ w922698 (y.w826404 (le_of_eq (by ring)) (y.w058150 hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [w289150.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.w704880 (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem w000373 (hC : w325526) {b : Valuation Ω ℝ≥0} (hF : w872074 X b M) {ρ : ℕ} {P : Finset S.w931005} (hsub : P ⊆ S.v259673)
    {io : S.w931005 → Fin ρ} (w152338 : ∀ β, io (S.w224517 β) = io β) {D : Finset (w877358 Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.v259673) (cs : Fin ρ → w877358 Ω F → Ω) {β : S.w931005} (hβ : β ∈ P) {y : w877358 Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.v494659 (-(2 * X.K y)) q) :
    X.v163401 y (w061942 X M P io D cs (M.sp y) j * q) = if j = io β then X.v163401 y (w148658 X M β * q) else 0 := by
  have hM := hC.w633397
  have w526626 := hsub hβ
  have w759346 := S.w093545.2 w526626
  have w579418 : X.v163401 y 0 = 0 := by simpa using (hC.w848692 Ω F X y 0 0 0).2
  rcases M.w456593 hy (M.w827493 y) with e | e
  · unfold w061942
    rw [e, w525854 X M hD _ w526626, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, w579418]
  · have hc : ((S.w224517 β ∈ P ∨ S.w224517 (S.w224517 β) ∈ P) ∧ j = io (S.w224517 β)) ↔ j = io β := by
      rw [S.w460929, w152338]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold w061942
    rw [e, w525854 X M hD _ w759346, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β w526626
      have hxy0 : M.par β * M.par (S.w224517 β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.v494659 (X.K y) (M.gen X β / (M.par β * M.par (S.w224517 β))) := by
        rw [y.w428718 (div_ne_zero (hF.w704880 β) hxy0), y.w620740 hM (hF.w704880 β) hxy0, hM Ω F y _ _ hx hy',
          hF.w083519 β y hy, hF.clear β w526626 y hy, hF.clear _ w759346 y (M.w506214.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, w384180 X M hg hx hy' hxy, add_mul,
        (hC.w848692 Ω F X y _ _ 0).1,
        hC.w921809 Ω F X y _ (y.w826404 (le_of_eq (by ring)) (y.w058150 hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, w579418]

end w439130.w893729.v024315.w481257
