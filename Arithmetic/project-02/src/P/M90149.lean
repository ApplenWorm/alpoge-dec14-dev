import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w754004

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w936439 (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (w081924 : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => w081924 _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem w226728 (hC : w325526) {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w815563 F S}
    (hV : w398337 b M) {β : S.w931005} {a : F} (ha0 : a ≠ 0) (w573381 : M.v β.1 a ≤ 1)
    (hr : β.2.v494659 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.v494659 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm w573381 ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.w978195 w573381).mp e1
  rw [hV.w675989 e1] at hr'
  have h1 := (β.2.w428718 hr0).mp hr
  have h2 := (β.2.w428718 (inv_ne_zero hr0)).mp hr'
  rw [β.2.w926864 hC.w633397 hr0] at h2
  unfold w815563.ev
  exact (β.2.v385516 hC hr0 hr).mpr (by omega)

theorem w929253 (hC : w325526) {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S}
    (hV : w398337 b M.tow815563) (β : S.w931005) :
    ∀ f, f ∈ w143334 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.v494659 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.v494659 0 (M.red i f) := by
    refine w936439 {f | M.v i f ≤ 1 ∧ P.v494659 0 (M.red i f)}
      ⟨by simp, by rw [hV.w239868]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.w668737]; simpa using P.w133803 hC.w041664 (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨w860464, h2'⟩
      exact ⟨hV.w924352 h1 w860464, by
        rw [hV.w315292 i a a' h1 w860464]; exact hC.w252861 L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨w860464, h2'⟩
      exact ⟨hV.w585049 h1 w860464, by
        rw [hV.w574632 i a a' h1 w860464]; simpa using P.w058150 hC.w633397 h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.w241795 h1]; exact P.w621548 hC.w633397 h2⟩
    · intro f
      by_cases w029106 : f = 0
      · left
        rw [w029106]
        exact ⟨by simp, by rw [hV.w239868]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.w156057 i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.w978195 heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.v121985 (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.w675989 heq, P.w926864 hC.w633397 hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.w156057 i _ hl.le).mpr hl)⟩
  unfold w143334
  exact Classical.epsilon_spec hex

variable [w030724 Ω F]

theorem w391071 (hC : w325526) (x : w877358 Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ w312554 x b ↔ x.v494659 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.w633397
  have hA := hC.w252861
  have hK := hC.w041664
  have hS := hC.w701526
  have h0 : x.val (0 : F) = 0 := (x.v089108 hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.v494659 0 f ∧ b (x.val f) ≤ 1 := by
    refine w936439 {f | x.v494659 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.w133803 hK (1 : Ω), by simp [x.v511997 hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨w860464, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 w860464, ?_⟩
      rw [x.v854966 hM hA hK hS h1 w860464]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨w860464, h2'⟩
      refine ⟨by simpa using x.w058150 hM h1 w860464, ?_⟩
      rw [x.v939105 hM hA hK hS h1 w860464, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.w621548 hM h1, by rwa [x.v286949 hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases w029106 : f = 0
      · left
        rw [w029106]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.v121985 g → x.v494659 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.v089108 hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.v121985 f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.w926864 hM w029106]
        omega
      · have w961853 : x.val f ≠ 0 := (x.v385516 hC w029106 (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.w981085 hC w029106 hz, ?_⟩
          rw [x.v122144 hC w029106 hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold w312554
  exact Classical.epsilon_spec hex

theorem w267296 (hC : w325526) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : w753444 L}
    {M : w289150 Ω F S} (h : w887255 X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.w931005} {a : F} (ha : a ∈ M.v129527 β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.v129527 β := by
  have hV := h.tow398337
  have hv1 : ∀ γ : S.w931005, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ w681963
    refine (hV.w978195 hγ).mpr fun h0 => w681963 ?_
    unfold w815563.ev
    rw [h0]
    exact (γ.2.v089108 hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have w615261 : M.ev (S.w224517 β) a ≠ 0 := by
    have := h.w901253 hb ha
    unfold w815563.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.w224517 β) ha.2.2 w615261
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have w107972 := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact w107972)
    have w288221 : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.w981085 hC ha0 ((x.v385516 hC ha0 hx0).mp w288221)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end w754004

theorem w754004 : w217064 := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : w325526 := k.w482450
  have h := k.v034729 hB X hM
  have hV := h.tow398337
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨w754004.w391071 hC x b.1, ?_, fun c _ => x.w329091 c, ?_⟩,
    fun β => ⟨w754004.w929253 hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [w754004.w391071 hC x b.1]
    exact ⟨x.w133803 hC.w041664 c,
      by rwa [x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(w754004.w391071 hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.w130204 Ω F x a).mpr hx0⟩
    have w107972 := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.v179990 _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le w107972.le hcst
  · intro c hc
    rw [w754004.w929253 hC hV β]
    have hO := M.w766522 hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro w264725
      refine ⟨fun x hx => (hC.w130204 Ω F x a).mp (w264725 x.R (fun c _ => x.w329091 c)
        fun a' ha' => (hC.w130204 Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := w264725 (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := w264725 (M.v (S.w224517 β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have w751357 : ∀ a' ∈ M.v129527 β, a' ∈ w143334 M β := fun a' ha' =>
      (w754004.w929253 hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨w751357 a ha, ?_, ?_, ?_⟩
    · unfold w815563.ev
      exact (h.w901253 hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, w264240⟩ := (w754004.w929253 hC hV β _).mp hinv
        exact (w754004.w267296 hC h hb ha
          (w754004.w226728 hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 w264240)).2
    · constructor
      · exact w754004.w267296 hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact w754004.w226728 hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end w439130.w893729.v084879
