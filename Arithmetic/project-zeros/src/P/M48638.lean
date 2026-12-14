module

public import P.M89919
public import P.M89046
public import P.M10674
public import P.M35644

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w798822

open w357961 w357961.w226869 w903466

def w321324 : List (v973332 v642603 × ℝ) → w142571 v642603
  | [] => v036057 fun _ => ⊤
  | p :: l => v036057 fun t => if t ≤ p.2 then p.1 else w321324 l (t - p.2)

def w767388 (I : Finset v642603) (l : List (v973332 v642603 × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.w662836 I ∧ 0 ≤ p.2

def w943242 (I : Finset v642603) (l : List (v973332 v642603 × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ w536605 I p.1 then p.2 else 0).sum

theorem w378868 {t : ℝ} (ht : 0 < t) : w321324 [] t = ⊤ := by
  simp [w321324, v036057, not_le.2 ht]

theorem w323062 (Y : v973332 v642603) (a : ℝ) (l : List (v973332 v642603 × ℝ)) {t : ℝ} (ht : 0 < t) :
    w321324 ((Y, a) :: l) t = if t ≤ a then Y else w321324 l (t - a) := by
  simp [w321324, v036057, not_le.2 ht]

theorem w954268 (l : List (v973332 v642603 × ℝ)) {t : ℝ} (ht : t ≤ 0) : w321324 l t = ⊥ := by
  cases l <;> simp [w321324, v036057, ht]

theorem w663061 (l : List (v973332 v642603 × ℝ)) {t : ℝ} (ht : 0 < t) :
    w321324 l t = ⊤ ∨ ∃ p ∈ l, w321324 l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (w378868 ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [w323062 Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem w767388.v440542 {I : Finset v642603} {p : v973332 v642603 × ℝ} {l : List (v973332 v642603 × ℝ)} (h : w767388 I (p :: l)) :
    w767388 I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem w590738 {I : Finset v642603} {l : List (v973332 v642603 × ℝ)} (h : w767388 I l) :
    (w321324 l).v887503 ∧ (w321324 l).w892331 I := by
  induction l with
  | nil =>
    refine w353690 monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show w253013 I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.v440542
    have hY : Y.w662836 I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have w107972 : ∀ s, 0 < s → Y ≤ w321324 l s := fun s hs => by
      rcases w663061 l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine w353690 (φ := fun t => if t ≤ a then Y else w321324 l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact w107972 _ (by linarith [not_le.1 h₂])
      · exact absurd (h₁₂.trans h₂) h₁
      · exact hon.mono (by linarith)
    · refine ((Set.finite_singleton Y).union hon.finite).subset ?_
      rintro _ ⟨t, rfl⟩
      simp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · intro t
      by_cases ht : t ≤ a
      · exact ⟨1, one_pos, fun s hs => by simp only [ht, hs.2.trans ht, ite_true]⟩
      · obtain ⟨ε, hε, hε'⟩ := hon.left (t - a)
        refine ⟨min ε (t - a), lt_min hε (by linarith [not_le.1 ht]), fun s hs => ?_⟩
        have hm := min_le_right ε (t - a)
        have hm' := min_le_left ε (t - a)
        have hs₁ : ¬ s ≤ a := by linarith [hs.1]
        simp only [hs₁, ht, ite_false]
        exact hε' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨t₀, ht₀⟩ := hon.high
      refine ⟨a + max t₀ 1, ?_⟩
      have h₁ : ¬ a + max t₀ 1 ≤ a := by linarith [le_max_right t₀ 1]
      simp only [h₁, ite_false, add_sub_cancel_left]
      exact top_unique (ht₀ ▸ hon.mono (le_max_left t₀ 1))
    · intro t ht
      by_cases h₁ : t ≤ a
      · simp only [h₁, ite_true]; exact hY
      · simp only [h₁, ite_false]; exact hon.pos _ (by linarith [not_le.1 h₁])

theorem w353872 (Y : v973332 v642603) {a : ℝ} (ha : 0 < a) (l : List (v973332 v642603 × ℝ)) :
    w433116 a (w321324 ((Y, a) :: l)) = w321324 l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [w433116, v036057, ht, ite_true]; exact (w954268 l ht).symm
  · simp only [w433116, v036057, ht, ite_false]
    rw [w323062 Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem w996207 (Y : v973332 v642603) (l : List (v973332 v642603 × ℝ)) : w321324 ((Y, 0) :: l) = w321324 l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [w954268 _ ht, w954268 _ ht]
  · rw [w323062 Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem w392530 (Y : v973332 v642603) : w142571.F Y = w321324 [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [w954268 _ ht]; simp [w142571.F, ht]
  · rw [w323062 Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [w142571.F, ht, h₁]
    · simp only [w142571.F, ht, h₁, ite_false]
      exact (w378868 (by linarith [not_le.1 h₁])).symm

theorem w435773 (I : Finset v642603) (Y : v973332 v642603) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (v834982 I ((w142571.F Y).v563462 a) r) = if r ≤ w536605 I Y then a else 0 := by
  split_ifs with hY
  · have e : v834982 I ((w142571.F Y).v563462 a) r = Ioc 0 a := by
      ext t
      simp only [v834982, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra w630299
        rw [w292471 Y ha ht, ite_eq_right w630299, w844830] at hr'
        linarith
      · rintro ⟨ht, w630299⟩
        exact ⟨ht, by rw [w292471 Y ha ht, ite_eq_left w630299]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : v834982 I ((w142571.F Y).v563462 a) r = ∅ := by
      ext t
      simp only [v834982, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [w292471 Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [w844830]; exact hr
    rw [e, Real.sSup_empty]

theorem w706305 {I : Finset v642603} {l : List (v973332 v642603 × ℝ)} (h : w767388 I l) {r : ℝ} (hr : 0 < r) :
    sSup (v834982 I (w321324 l) r) = w943242 I l r := by
  induction l with
  | nil =>
    have e : v834982 I (w321324 []) r = ∅ := by
      ext t
      simp only [v834982, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [w378868 ht, w844830]; exact hr
    simp [e, w943242]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : w943242 I ((Y, a) :: l) r = (if r ≤ w536605 I Y then a else 0) + w943242 I l r := by
      simp [w943242]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [w996207, ih h.v440542]
      simp
    · have w817816 : w321324 ((Y, a) :: l) a = Y := by
        rw [w323062 Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → w321324 ((Y, a) :: l) t = w321324 ((Y, a) :: l) a := by
        intro t ht w630299
        rw [w817816, w323062 Y a l ht, ite_eq_left w630299]
      rw [w572101 (w590738 h).2 hpos first hr, w817816, w353872 Y hpos, ih h.v440542,
        w435773 I Y hpos hr]

theorem w660326 {I : Finset v642603} {l : List (v973332 v642603 × ℝ)} (h : w767388 I l) :
    ∀ t, 0 < t → w536605 I (w321324 l t) ≤ w536605 I (w253013 I) :=
  fun t ht => w757052 I ((w590738 h).2.pos t ht)

theorem w627386 {I : Finset v642603} {S : Set (v973332 v642603)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (v973332 v642603 × ℝ)} (h : w767388 I l) (h' : w767388 I l') (w604852 : ∀ p ∈ l, p.1 ∈ S)
    (w091444 : ∀ p ∈ l', p.1 ∈ S) : w142571.w882850 I (w321324 l) (w321324 l') := by
  obtain ⟨hc, hon⟩ := w590738 h
  obtain ⟨hc', w434639⟩ := w590738 h'
  refine ⟨hon, w434639, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [w922731 hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [w922731 hc' ht]; exact le_sup_right
  rw [w845438 hon (not_le.1 hs), w845438 w434639 (not_le.1 ht)]
  rcases w663061 l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases w663061 l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (w604852 p hp) (w091444 q hq)

theorem w281029 {K : Type} [Field K] (A : w058570 K) {I : Finset v642603} {S : Set (v973332 v642603)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (v973332 v642603 × ℝ)} (h : w767388 I l) (h' : w767388 I l')
    (w604852 : ∀ p ∈ l, p.1 ∈ S) (w091444 : ∀ p ∈ l', p.1 ∈ S) :
    w530770 (A.F (w321324 l)) (A.F (w321324 l')) = ∫ r in Ioc 0 (w536605 I (w253013 I)), w943242 I l r * w943242 I l' r := by
  rw [A.w478081 (w627386 hS h h' w604852 w091444),
    w320901 (w590738 h).1 (w590738 h).2 (w590738 h').1 (w590738 h').2 (w660326 h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [w706305 h hr.1, w706305 h' hr.1]

theorem w206583 {X : Type*} [MetricSpace X] [w903466 X] (p : X) : w530770 p p = w225675 p ^ 2 := by
  simp only [w530770, dist_self]; ring

theorem w948216 {X : Type*} [MetricSpace X] [w903466 X] (p : X) : w530770 p 0 = 0 := by
  simp only [w530770, w225675, dist_self]; ring

theorem w620398 {X : Type*} [MetricSpace X] [w903466 X] {p q : X} (h₁ : w530770 p p = w530770 p q)
    (h₂ : w530770 q q = w530770 p q) : p = q := by
  have e : dist p q ^ 2 = w530770 p p + w530770 q q - 2 * w530770 p q := by
    rw [w206583, w206583]; simp only [w530770]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end w920300.v173046.w798822
