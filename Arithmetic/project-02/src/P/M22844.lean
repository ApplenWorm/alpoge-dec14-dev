import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w218418

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def v121055 (S : w753444 L) (I : Set S.ι) (hI : I.Nonempty) : w753444 L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  w482450 i := S.w482450 i.1
  X i := S.X i.1
  w224517 := id
  pos := hI.to_subtype
  w460929 _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def w086876 {S : w753444 L} (M : w289150 Ω F S) (I : Set S.ι) (hI : I.Nonempty) : w815563 F (v121055 S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem w268432 {b : Valuation Ω ℝ≥0} {S : w753444 L} {M : w289150 Ω F S}
    (h : w398337 b M.tow815563) (I : Set S.ι) (hI : I.Nonempty) : w398337 b (w086876 M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  w315292 i := h.w315292 i.1
  w574632 i := h.w574632 i.1
  w369072 i := h.w369072 i.1
  w156057 i := h.w156057 i.1
  w429765 i := h.w429765 i.1
  frame i := h.frame i.1

def v602423 {S : w753444 L} (I : Set S.ι) (hI : I.Nonempty) (σ : (v121055 S I hI).w931005) : S.w931005 := ⟨σ.1.1, σ.2⟩

theorem w624309 {S : w753444 L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (v602423 I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [v602423] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem w043295 {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (hC : w325526)
    {g : K} (hg : g ≠ 0) :
    (v964276 k g).w438562 = ∑ x ∈ (hC.w907986 k K g hg).toFinset, max 0 (-x.v121985 g) := by
  unfold v211053.w438562 Finsupp.sum
  have hs : (v964276 k g).support = (hC.w907986 k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, v432712 hC.w907986 hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [v432712 hC.w907986 hg]

theorem w364792 {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (w573381 : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 w573381
      _ = v := one_mul v
  · simp [hp]

theorem w242702 {b : Valuation Ω ℝ≥0} (hb : w338792 L b) (hG : w984841.w591194)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : w549286 b w ((u - w220534 Ω l)⁻¹) ↔ w549286 b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.v159485 l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.v159485 l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [w220534] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [w220534, sub_eq_add_neg]

end w218418

namespace w218418

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w063401 (k : w032377) (hR : w062003) [w030724 Ω F] {t : Ω} (ht : v696127 L t) (X : Frame Ω F)
    (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S} (hM : w690427 b.1 M) {u : F}
    (hu : ∀ w, w549286 b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.w931005) : u ∈ M.v129527 β ∨ u⁻¹ ∈ M.v129527 β := by
  have hC : w325526 := k.w482450
  have hb : w338792 L b.1 := k.v830802 ht b
  have hV : w398337 b.1 M.tow815563 := hM.tow398337
  have hMod : w887255 X b.1 M := k.v034729 ht X hM
  have hK := k.v508934 ht hM
  let I : Set S.ι := {i | w549286 b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, w573381⟩ := k.w117481 L Ω F b.1 hb u (w984841.w904007 hc)
      (hC.w438562 Ω F u hc).1
    have h0 := (w573381 (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show w549286 b.1 (M.v i) u by rw [hi]; exact h0⟩
  let w282760 : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - w220534 Ω l') < 1 then h.choose else 0
  let w757149 : Finset L := (insert β (insert (S.w224517 β) S.v259673)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image w282760
  have := hb.v951725
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset w757149
  have hul : u - w220534 Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have w239942 : ∀ i, M.v i (w220534 Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.v159485 l
  have w111912 : ∀ i ∈ I, M.v i (u - w220534 Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.v159485 l)
  have hvf : ∀ i, M.v i (u - w220534 Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [w111912 i hi]
    · have hn := (k.w349476 L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - w220534 Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - w220534 Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ w282760 i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - w220534 Ω (w282760 i)) < 1 := by
          simp only [w282760, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - w220534 Ω l = (u - w220534 Ω (w282760 i)) + w220534 Ω (w282760 i - l) := by
          simp only [w220534, map_sub]
          ring
        have e2 : M.v i (w220534 Ω (w282760 i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (w220534 Ω l) < M.v i u := lt_of_le_of_lt (w239942 i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - w220534 Ω l)⁻¹ with w388461
  have w029106 : f ≠ 0 := inv_ne_zero hul
  have w917776 : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [w388461, map_inv₀, w111912 i hi, inv_one]
  have w937357 : ∀ i ∈ I, ∀ P : w877358 L (S.K i), P.v121985 (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (w549286.w995748 (show w549286 b.1 (M.v i) u from hi))
    have hrs : M.red i (u - w220534 Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.w286203 hu1 (w239942 i), hV.w369072]
    have w713276 : M.red i (u - w220534 Ω l) ≠ 0 := (hV.w978195 (le_of_eq (w111912 i hi))).1 (w111912 i hi)
    rw [w388461, hV.w675989 (w111912 i hi), P.w926864 hC.w633397 w713276, hrs] at hP
    rw [hrs] at w713276
    have w112245 : P.v494659 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 w112245
  have w926297 : ∀ i ∈ I, ∀ P : w877358 L (S.K i), P.v121985 (M.red i f) < 0 →
      (⟨i, P⟩ : S.w931005) ∉ S.v259673 ∧ (⟨i, P⟩ : S.w931005) ≠ β ∧ (⟨i, P⟩ : S.w931005) ≠ S.w224517 β := by
    intro i hi P hP
    have e := w937357 i hi P hP
    have w660186 : ∀ γ ∈ insert β (insert (S.w224517 β) S.v259673), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => w660186 _ (by simp [h]) e, fun h => w660186 _ (by simp [h]) e,
      fun h => w660186 _ (by simp [h]) e⟩
  let Z := (hC.w907986 Ω F f w029106).toFinset
  have w810971 : ∀ i ∈ I, ∀ P : w877358 L (S.K i), P.v121985 (M.red i f) < 0 →
      P.v121985 (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.v121985 f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := w926297 i hi P hP
    have h1 := k.v739766 ht hM ⟨i, P⟩ w029106
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.w697669 ⟨i, P⟩ f 1 (by rw [one_smul]; exact w917776 i hi)
    rw [one_smul] at h2
    have w339905 : S.w224517 ⟨i, P⟩ = ⟨i, P⟩ := S.w104225.1 hn
    have h3 : M.w361913 ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.v121985 f else 0 :=
      M.w151807 hC _ w029106
    have h4 : P.v121985 (M.red i f) = M.w361913 ⟨i, P⟩ f := by
      unfold w289150.w361913
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [w289150.Over, w339905, or_self]
  have hbound : ∀ i ∈ I, ∀ P : w877358 L (S.K i), max 0 (-P.v121985 (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.v121985 f) else 0 := by
    intro i hi P
    by_cases hP : P.v121985 (M.red i f) < 0
    · rw [max_eq_right (by omega), w810971 i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := w926297 i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have w613110 : v954533 b.1 (w086876 M I hI).v f := by
    intro w
    rw [w242702 hb k.w349476 w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show w549286 b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have w795580 := k.w906404 L Ω F b.1 (v121055 S I hI) (w086876 M I hI) hb (w268432 hV I hI) f w613110
  have w945032 : ∀ i : (v121055 S I hI).ι, (w086876 M I hI).red i f ≠ 0 := fun i =>
    (hV.w978195 (le_of_eq (w917776 i.1 i.2))).1 (w917776 i.1 i.2)
  let T := (Finset.univ : Finset (v121055 S I hI).ι).sigma fun i =>
    (hC.w907986 L ((v121055 S I hI).K i) ((w086876 M I hI).red i f) (w945032 i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.v121985 f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.v121985 f) else 0 := by
    rw [← w043295 hC w029106, w795580]
    calc ∑ i : (v121055 S I hI).ι, (v964276 L ((w086876 M I hI).red i f)).w438562
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = v602423 I hI σ ∧ ¬M.Over x β then max 0 (-x.v121985 f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [w043295 hC (w945032 i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = v602423 I hI σ ∧ ¬M.Over x β then max 0 (-x.v121985 f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          w364792 T (v602423 I hI) (w624309 I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.v121985 f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.v494659 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.v121985 f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.v121985 f) else 0)
        + if ¬M.Over y β then max 0 (-y.v121985 f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.v121985 f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases w859824 : x ∈ Z
    · have hz := key x w859824
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.v121985 f = 0 := by simpa [Z] using w859824
      exact Or.inr (by omega)
  have w439759 : f ∈ M.v129527 β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, w000881⟩ := hunit f w439759
  have w005232 : w220534 Ω l ∈ M.v129527 β := M.w766522 hC hV β (hb.v159485 l)
  by_cases h0 : M.ev β f = 0
  · right
    have w001337 : 1 + w220534 Ω l * f ∈ M.v129527 β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem w005232 w439759)
    obtain ⟨-, -, -, w597734⟩ := hunit _ w001337
    have w039659 : M.ev β (1 + w220534 Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + w220534 Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.w315292 _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (w239942 _) (hvf _)),
          hV.w574632 _ _ _ (w239942 _) (hvf _), hV.w369072, hV.w668737]
      have w112245 := (hMod.value β f w439759).1
      have h1r : β.2.v494659 1 (M.red β.1 f) := (β.2.v089108 hC w112245).1 h0
      have h2 : β.2.v494659 1 (M.red β.1 (1 + w220534 Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.w058150 hC.w633397 (β.2.w133803 hC.w041664 l) h1r
      exact β.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h2
    have hinv := (w597734.1 (by rw [w039659]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + w220534 Ω l * f)⁻¹ := by
      have h1 : (u - w220534 Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + w220534 Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ w029106, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem w439759 hinv
  · left
    have hinv := (w000881.1 h0).2
    rw [w388461, inv_inv] at hinv
    have e : u = (u - w220534 Ω l) + w220534 Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv w005232

end w218418

theorem w218418 : w956653 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : w325526 := k.w482450
  have hV : w398337 b.1 M.tow815563 := hM.tow398337
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.w766522 hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.w766522 hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact w218418.w063401 k hR ht X b hM hu hc β

end w439130.w893729.v084879
