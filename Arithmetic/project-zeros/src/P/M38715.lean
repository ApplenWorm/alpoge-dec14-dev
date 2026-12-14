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
    rw [w766543.w190981 (s + t) φ hS, w766543.w190981 s φ (T.w647272 t S hS), w766543.w190981 t _ hS,
      w766543.w039986 s t (w766543.w365692 _ hS), sub_sub]
private theorem w798218 (t : ℝ) (hS : S ∈ T.C ι) : T.w857491 (-t) (T.w857491 t S) = S := by
  rw [← w571527 _ _ hS, neg_add_cancel, w033000 hS]
private theorem w443418 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.w857491 t S ≤ T.w857491 t S' :=
  w733473 (T.w647272 t S hS) (T.w647272 t S' hS') fun n => by
    rw [w766543.w190981 t _ hS']
    exact ((w766543.w460724 (n : ℝ) _).trans (w766543.w190981 t _ hS).le).trans <|
      w766543.w282671 t (w766543.w365692 _ hS) (w766543.w365692 _ hS') (w766543.w064558 _ h)
theorem w369498 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t S ≤ T.w857491 t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, w443418 t hS hS'⟩
  have := w443418 (-t) (T.w647272 t S hS) (T.w647272 t S' hS') h
  rwa [w798218 t hS, w798218 t hS'] at this
theorem w884251 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.w857491 t S ≤ T.w857491 s S := by
  rw [show t = s + (t - s) by ring, w571527 s _ hS]
  exact w443418 s (T.w647272 _ S hS) hS (T.w181628 _ (sub_nonneg.2 h) S hS)
private theorem w513664 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t S ≤ S' ↔ S ≤ T.w857491 (-t) S' := by
  rw [← w369498 (-t) (T.w647272 t S hS) hS', w798218 t hS]
private theorem w771026 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.w857491 t S' ↔ T.w857491 (-t) S ≤ S' := by
  rw [← w369498 (-t) hS (T.w647272 t S' hS'), w798218 t hS']
theorem w831405 (t : ℝ) : T.w857491 t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((w513664 t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem w268126 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t (S ⊔ S') = T.w857491 t S ⊔ T.w857491 t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.w647272 t S hS) (T.w647272 t S' hS')
  exact le_antisymm
    ((w513664 t h h').2 (sup_le ((w513664 t hS h').1 le_sup_left) ((w513664 t hS' h').1 le_sup_right)))
    (sup_le (w443418 t hS h le_sup_left) (w443418 t hS' h le_sup_right))
theorem w328765 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.w857491 t (S ⊓ S') = T.w857491 t S ⊓ T.w857491 t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.w647272 t S hS) (T.w647272 t S' hS')
  exact le_antisymm (le_inf (w443418 t h hS inf_le_left) (w443418 t h hS' inf_le_right))
    ((w771026 t h' h).2 (le_inf ((w771026 t h' hS).1 inf_le_left) ((w771026 t h' hS').1 inf_le_right)))
theorem w956639 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.w857491 t (S.map g) = (T.w857491 t S).map g := by
  have hg := T.w944867 g S hS
  refine w766543.w005440 (T.w647272 t _ hg) (T.w944867 g _ (T.w647272 t S hS)) fun φ => ?_
  rw [w766543.w190981 t φ hg, w766543.w351920 (φ - t) g S,
    w766543.w595153 t g (w766543.w365692 _ hS) (w766543.w043934 _), w766543.w025931,
    ← w766543.w190981 t φ hS, w766543.w351920 φ g (T.w857491 t S)]
private theorem w381877 (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.w857491 t A).v663963 g ↔ T.w857491 (-t) X ≤ A.v663963 g := by
  rw [← v747052.Sub.w122697, ← v747052.Sub.w122697, ← w956639 _ g hX, w771026 t (T.w944867 g X hX) hA]
theorem w333525 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.w857491 t (S ⊓ B.v663963 g) = T.w857491 t S ⊓ (T.w857491 t B).v663963 g := by
  have hL := T.w088030 g S hS B hB
  have hR := T.w088030 g _ (T.w647272 t S hS) _ (T.w647272 t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, w381877 t g (T.w647272 t _ hL) hB, w798218 t hL]
    exact ⟨w443418 t hL hS inf_le_left, inf_le_right⟩
  · rw [w771026 t hR hL, le_inf_iff, ← w381877 t g hR hB]
    exact ⟨(w771026 t hR hS).1 inf_le_left, inf_le_right⟩
theorem w309448 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.w857491 t (S.w530411 B) = (T.w857491 t S).w530411 (T.w857491 t B) := by
  have hL := T.w576429 S hS B hB
  have hR := T.w576429 _ (T.w647272 t S hS) _ (T.w647272 t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.w857491 t A).w530411 (T.w857491 t B') ↔ T.w857491 (-t) X ≤ A.w530411 B') := by
    intro X hX A B' hA hB'
    rw [v747052.Sub.w747032, v747052.Sub.w747032, le_inf_iff, le_inf_iff, w381877 t _ hX hA, w381877 t _ hX hB']
  refine le_antisymm ((key (T.w647272 t _ hL) hS hB).2 (w798218 t hL).le) ?_
  exact (w771026 t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem w972527 (n : T.Sub Unit) : n.pow Unit = n := v747052.Sub.w972527 n
private theorem v445626 {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem w860660 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.w857491 t (s.sup A) = s.sup fun j => T.w857491 t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w831405 t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, w268126 t (h j) (v445626 s h), ih]
theorem w603950 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    v747052.Sub.v814383 v V ∈ T.C ι :=
  v445626 _ fun i => T.w944867 _ _ (h i)
theorem w916138 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.w857491 t (v747052.Sub.v814383 v V) = v747052.Sub.v814383 v fun i => T.w857491 t (V i) := by
  unfold v747052.Sub.v814383
  rw [w860660 t Finset.univ (A := fun i => v747052.Sub.v345744 (fun j => v j i) (V i)) fun i =>
    T.w944867 _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => w956639 t _ (h i)
private theorem w165772 [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = v747052.Sub.v814383 (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [v747052.Sub.v795506]
    refine v747052.Sub.w730841 (fun j => w996693 ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => v747052.Sub.v345744 (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, w996693, Matrix.one_apply]
  · have := v747052.Sub.w458927 (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [v747052.Sub.w972527] at this
theorem v027533 {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact w165772 (ι := ι) n ▸ w603950 1 fun _ => h
theorem w112326 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.tow738040.v027533 h
theorem w943659 (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.w857491 t (n.pow ι) = (T.w857491 t n).pow ι := by
  classical
  rw [w165772, w916138 t 1 fun _ => h, w165772]
theorem w366062 (t : ℝ) (hS : S ∈ T.L ι) : T.w857491 t S ∈ T.L ι := w766543.w366062 t hS
private theorem w114951 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.w247121 φ S) (T.w247121 φ S') := by
  rw [w766543.w565875 hS hS']
  exact (w766543.w785846 S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem w530617 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.w857491 t S) (T.w857491 t S') = T.rel S S' := by
  rw [w114951 (T.w647272 t S hS) (T.w647272 t S' hS'), w114951 hS hS']
  simp_rw [w766543.w190981 t _ hS, w766543.w190981 t _ hS',
    w766543.w677479 t (w766543.w365692 _ hS) (w766543.w365692 _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.w247121 φ S) (T.w247121 φ S'))
theorem w823448 (t : ℝ) (hS : S ∈ T.L ι) :
    T.tow738040.w907786 (T.w857491 t S) = T.tow738040.w907786 S - t * Fintype.card ι := by
  rw [w766543.w241341 t hS, w738040.w645241]
  ring
theorem w440715 (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, w766543.w063108 hS⟩
theorem w731342 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := w766543.w731342 hS
theorem w629995 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.v498322 S S' = T.tow738040.w907786 S - T.tow738040.w907786 S' :=
  (w738040.w585891 ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem w078413 (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.tow738040.w907786 (T.w247121 φ S)) atTop (𝓝 (T.tow738040.w907786 S)) := by
  have e : ∀ φ : ℝ, T.tow738040.w907786 (T.w247121 φ S) = T.tow738040.w907786 S + (T.rel (T.w247121 φ S) S).toReal := fun φ => by
    have := w629995 (w766543.w365692 φ (T.w455080 ι hS)) hS
    rw [v498322, T.w644840 (w766543.w460724 φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.w247121 φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.w650781 (T.w857491 φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.tow738040.w907786 S)
theorem w886828 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.w247121 φ S) (T.w247121 φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [w114951 hS hS']
  exact tendsto_atTop_iSup (w766543.w785846 S S')
private theorem w120445 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (w861866 : T.rel S' D ≠ ∞) : T.v498322 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.w961613] at e
  rw [T.w961613, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at w861866
  rw [v498322, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add w861866.1 w861866.2]
  ring
theorem w927470 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.v498322 S U = T.v498322 S S' + T.v498322 S' U := by
  have w881442 : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.w668624 _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.w961613]
    exact w881442 h₂ (by rw [T.w961613]; exact w881442 h₁ h₃)
  have w750049 : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have w116464 : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [w120445 w750049 w116464 (w881442 h₁ f') (w881442 h₄ f'), w120445 w750049 inf_le_left (w881442 h₁ f') f',
    w120445 inf_le_left w116464 f' (w881442 h₄ f')]
  ring
theorem w281191 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.w622294 (Set.range A) (T.w891779 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.w247121 φ (T.w891779 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := w766543.w460699 hA anti
  exact w766543.w971194 h ▸ ⟨h, lim⟩
theorem w999017 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.w171192 (Set.range A) (T.v164534 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.v164534 (Set.range A)) (T.w247121 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := w766543.w300403 hA mono hU le
  exact w766543.w171873 h ▸ ⟨h, lim⟩
end v556251

end w357961
