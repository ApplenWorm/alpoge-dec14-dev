module

public import P.M52314
import P.M72382

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem w909028 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
theorem w733473 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.w247121 φ S') : S ≤ S' :=
  w766543.w733473 hS hS' h
theorem w033000 (hS : S ∈ T.C ι) : T.w857491 0 S = S :=
  w766543.w005440 (T.w647272 0 S hS) hS fun φ => by
    rw [w766543.w190981 0 φ hS, w766543.w084305 (w766543.w365692 _ hS), sub_zero]
theorem w571527 (s t : ℝ) (hS : S ∈ T.C ι) : T.w857491 (s + t) S = T.w857491 s (T.w857491 t S) :=
  w766543.w005440 (T.w647272 _ S hS) (T.w647272 s _ (T.w647272 t S hS)) fun φ => by
    rw [w766543.w190981 _ φ hS, w766543.w190981 s φ (T.w647272 t S hS), w766543.w190981 t _ hS,
      w766543.w039986 s t (w766543.w365692 _ hS), sub_sub]
private theorem w798218 (t : ℝ) (hS : S ∈ T.C ι) : T.w857491 (-t) (T.w857491 t S) = S := by
  rw [← w571527 _ _ hS, neg_add_cancel, w033000 hS]
private theorem w167661 (t : ℝ) (hS : S ∈ T.C ι) : T.w857491 t (T.w857491 (-t) S) = S := by
  rw [← w571527 _ _ hS, add_neg_cancel, w033000 hS]
private theorem w443418 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.w857491 t S ≤ T.w857491 t S' :=
  w733473 (T.w647272 t S hS) (T.w647272 t S' hS') fun n => (w766543.w460724 n _).trans <| by
    rw [w766543.w190981 t _ hS, w766543.w190981 t _ hS']
    exact w766543.w282671 t (w766543.w365692 _ hS) (w766543.w365692 _ hS') (w766543.w064558 _ h)
theorem w369498 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t S ≤ T.w857491 t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, w443418 t hS hS'⟩
  simpa only [w798218 t hS, w798218 t hS'] using w443418 (-t) (T.w647272 t S hS) (T.w647272 t S' hS') h
private theorem w513664 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t S ≤ S' ↔ S ≤ T.w857491 (-t) S' := by
  rw [← w369498 t hS (T.w647272 _ S' hS'), w167661 t hS']
private theorem w771026 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.w857491 t S' ↔ T.w857491 (-t) S ≤ S' := by
  rw [← w369498 t (T.w647272 _ S hS) hS', w167661 t hS]
theorem w884251 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.w857491 t S ≤ T.w857491 s S := by
  rw [← sub_add_cancel t s, w571527 _ _ hS]
  exact T.w181628 _ (sub_nonneg.2 h) _ (T.w647272 s S hS)
theorem w831405 (t : ℝ) : T.w857491 t (⊥ : T.Sub ι) = ⊥ :=
  w766543.w005440 (T.w647272 t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [w766543.w190981 t φ (T.bot_mem' ι), w247121, w247121, bot_sup_eq, bot_sup_eq, w766543.w025931]
theorem w268126 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t (S ⊔ S') = T.w857491 t S ⊔ T.w857491 t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.w647272 t S hS) (T.w647272 t S' hS')
  exact le_antisymm
    ((w513664 t hs ht).2 (sup_le ((w513664 t hS ht).1 le_sup_left) ((w513664 t hS' ht).1 le_sup_right)))
    (sup_le (w443418 t hS hs le_sup_left) (w443418 t hS' hs le_sup_right))
theorem w328765 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t (S ⊓ S') = T.w857491 t S ⊓ T.w857491 t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.w647272 t S hS) (T.w647272 t S' hS')
  exact le_antisymm (le_inf (w443418 t hs hS inf_le_left) (w443418 t hs hS' inf_le_right))
    ((w771026 t ht hs).2 (le_inf ((w771026 t ht hS).1 inf_le_left) ((w771026 t ht hS').1 inf_le_right)))
theorem w956639 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.w857491 t (S.map g) = (T.w857491 t S).map g := by
  have hg := T.w944867 g S hS
  refine w766543.w005440 (T.w647272 t _ hg) (T.w944867 g _ (T.w647272 t S hS)) fun φ => ?_
  rw [w766543.w190981 t φ hg, w766543.w351920, w766543.w595153 t g (w766543.w365692 _ hS) (w766543.w043934 _), w766543.w025931,
    w766543.w351920, w766543.w190981 t φ hS]
theorem w333525 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.w857491 t (S ⊓ B.v663963 g) = T.w857491 t S ⊓ (T.w857491 t B).v663963 g := by
  have hs := T.w088030 g S hS B hB
  have ht := T.w088030 g _ (T.w647272 t S hS) _ (T.w647272 t B hB)
  refine le_antisymm (le_inf (w443418 t hs hS inf_le_left) (v747052.Sub.w122697.1 ?_))
    ((w771026 t ht hs).2 (le_inf ((w771026 t ht hS).1 inf_le_left) (v747052.Sub.w122697.1 ?_)))
  · rw [← w956639 t g hs]
    exact w443418 t (T.w944867 g _ hs) hB (v747052.Sub.w122697.2 inf_le_right)
  · rw [← w956639 _ g ht]
    exact (w771026 t (T.w944867 g _ ht) hB).1 (v747052.Sub.w122697.2 inf_le_right)
theorem w309448 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.w857491 t (S.w530411 B) = (T.w857491 t S).w530411 (T.w857491 t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.w530411 Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← v747052.Sub.w182493, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, v747052.Sub.v117787]
  rw [e, e, w268126 t (T.w944867 _ S hS) (T.w944867 _ B hB), w956639 t _ hS, w956639 t _ hB]
private theorem v445626 {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem w860660 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.w857491 t (s.sup A) = s.sup fun j => T.w857491 t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact w831405 t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, w268126 t (h j) (v445626 s h), ih]
private theorem w362738 (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (w051120 ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => v747052.Sub.w004256.2 (v747052.Sub.v998217.1 hx j))
    (v747052.Sub.w730841 _ _ (w020551 ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (w051120 ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [v747052.Sub.w972527] using v747052.Sub.w458927 (w051120 ℤ fun _ : Unit => j).transpose n
theorem v027533 {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [w362738]
  exact v445626 _ fun _ => T.w944867 _ n h
theorem w112326 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := w738040.v027533 h
theorem w943659 (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.w857491 t (n.pow ι) = (T.w857491 t n).pow ι := by
  rw [w362738, w362738, w860660 t _ fun _ => T.w944867 _ n h]
  simp only [w956639 t _ h]
theorem w972527 (n : T.Sub Unit) : n.pow Unit = n := v747052.Sub.w972527 n
theorem w603950 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    v747052.Sub.v814383 v V ∈ T.C ι := v445626 _ fun i => T.w944867 _ _ (h i)
theorem w916138 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.w857491 t (v747052.Sub.v814383 v V) = v747052.Sub.v814383 v fun i => T.w857491 t (V i) :=
  (w860660 t _ fun i => T.w944867 _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => w956639 t _ (h i))
theorem w366062 (t : ℝ) (hS : S ∈ T.L ι) : T.w857491 t S ∈ T.L ι := w766543.w366062 t hS
private theorem w163631 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.w247121 φ S) (T.w247121 φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := w766543.w785846 S S'
  rw [w766543.w565875 hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem w530617 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.w857491 t S) (T.w857491 t S') = T.rel S S' := by
  refine tendsto_nhds_unique (w163631 (T.w647272 t S hS) (T.w647272 t S' hS'))
    (((w163631 hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [w766543.w190981 t φ hS, w766543.w190981 t φ hS', w766543.w677479 t (w766543.w365692 _ hS) (w766543.w365692 _ hS'), sub_eq_add_neg]
  rfl
theorem w823448 (t : ℝ) (hS : S ∈ T.L ι) :
    T.tow738040.w907786 (T.w857491 t S) = T.tow738040.w907786 S - t * Fintype.card ι := by
  rw [w766543.w241341 t hS, w738040.w645241, neg_mul, sub_eq_add_neg]
theorem w440715 (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, w766543.w063108 hS⟩
theorem w731342 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := w766543.w731342 hS
theorem w078413 (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.tow738040.w907786 (T.w247121 φ S)) atTop (𝓝 (T.tow738040.w907786 S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.w857491 φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.tow738040.w907786 S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := w738040.w585891 (N := T.tow738040) ⟨_, w766543.w365692 φ (T.w455080 ι hS)⟩ ⟨S, hS⟩
  rw [T.w644840 (w766543.w460724 φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.tow924590.w190774 _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem w886828 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.w247121 φ S) (T.w247121 φ S')) atTop (𝓝 (T.rel S S')) := w163631 hS hS'
theorem w629995 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.v498322 S S' = T.tow738040.w907786 S - T.tow738040.w907786 S' :=
  (w738040.w585891 (N := T.tow738040) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem w120445 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (w861866 : T.rel S' D ≠ ∞) :
    T.v498322 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.w961613] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at w861866
  rw [v498322, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add w861866.1 w861866.2, inf_comm S' S]
  ring
theorem w927470 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.v498322 S U = T.v498322 S S' + T.v498322 S' U := by
  have w861866 : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.w668624 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.w961613]
    · rw [T.w961613]
      exact T.tow924590.w473026 inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, w861866⟩) (T.w668624 _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [w120445 l₁ inf_le_right (fin S h₁) (fin U h₄), w120445 l₁ l₂ (fin S h₁) w861866,
    w120445 l₂ inf_le_right w861866 (fin U h₄)]
  ring
theorem w281191 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.w622294 (Set.range A) (T.w891779 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.w247121 φ (T.w891779 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := w766543.w460699 hA anti
  rw [w766543.w971194 hS]
  exact ⟨hS, lim⟩
theorem w999017 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.w171192 (Set.range A) (T.v164534 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.v164534 (Set.range A)) (T.w247121 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := w766543.w300403 hA mono hU le
  rw [w766543.w171873 hS]
  exact ⟨hS, lim⟩
end v556251

end w357961
