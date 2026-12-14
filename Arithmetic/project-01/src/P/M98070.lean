module

public import P.M83657

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961
universe u
open v747052 v747052.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem w756613.w176110 (f : A → B) (w : w756613 R A ι) :
    ∃ w' : w756613 R B ι, ∀ (M : v747052.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.v663963 t) (hw M U)⟩

private theorem w756613.w811638 (w : w756613 R A ι) (κ : Type) [Fintype κ] : ∃ w' : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.v361912 fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : w756613 R A (ι × κ), ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).v663963 (w996693 R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(w756613.bot Unit).comap 0, fun _ _ => v306500 _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (w996693 R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [v288430] using key Finset.univ

private theorem w756613.w348640 (w : w756613 R A ι) (w' : w756613 R A κ) : ∃ p : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).w668941 (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := w756613.w811638.{u} w κ
  obtain ⟨b, hb⟩ := w756613.w811638.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [w668941, ← ha, ← hb]
  rfl

theorem w756613.w923869 {I : Type*} {l : Filter I} {M : I → v747052.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, v747052.v556251 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : w756613 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem w322504.w137246 {I : Type*} {l : Filter I} [l.NeBot] {M : I → w322504.{u} R} {N : w322504.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : w756613 R A ι), Tendsto (fun i => w322504.w553964 (M := M i) (w.eval (U i))) l
      (𝓝 (w322504.w553964 (M := N) (w.eval V))))
    {𝒱 w218542 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, v747052.v556251 (𝒱 i)) (c' : ∀ i, v747052.v556251 (w218542 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (w218542 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ w218542 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : v747052.v968609 (Set.range fun a : Subtype p => V a) ι S) (hT : v747052.v968609 (Set.range fun a : Subtype p' => V a) κ T) :
    w322504.w553964 (M := N) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T := by
  obtain ⟨w, rfl⟩ := (v747052.w074639 _ _).1 hS
  obtain ⟨w', rfl⟩ := (v747052.w074639 _ _).1 hT
  obtain ⟨s, hs⟩ := w756613.w176110.{u} Subtype.val w
  obtain ⟨t, ht⟩ := w756613.w176110.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := w756613.w348640.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [w756613.w923869 c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    w756613.w923869 c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end w357961
