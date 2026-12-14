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
    obtain ⟨v, w573381⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [w756613.eval, w573381, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, w573381⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [w756613.eval, w573381, hv']⟩
  | map t _ h =>
    obtain ⟨v, w573381⟩ := h
    exact ⟨.map t v, fun M U => by simp only [w756613.eval, w573381]⟩
  | comap t _ h =>
    obtain ⟨v, w573381⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [w756613.eval, w573381]⟩

private theorem w756613.w851549 {J : Type} (s : Finset J) (w : J → w756613 R A ι) : ∃ w' : w756613 R A ι,
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [w756613.eval, v306500, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, w573381⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [w756613.eval, w573381, Finset.inf_insert]⟩

private theorem w756613.w811638 (w : w756613 R A ι) (κ : Type) [Fintype κ] : ∃ w' : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.v361912 fun _ : κ => w.eval U := by
  obtain ⟨v, w573381⟩ := w756613.w851549 (Finset.univ : Finset κ) fun j => .comap (w996693 R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [w573381, Sub.v288430]; rfl⟩

open Classical in
private theorem w756613.w348640 (w : w756613 R A ι) (w' : w756613 R A κ) : ∃ p : w756613 R A (ι × κ),
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).w668941 (w'.eval U) := by
  obtain ⟨v, w573381⟩ := w756613.w811638 w κ
  obtain ⟨v', hv'⟩ := w756613.w811638 w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.w668941, ← w573381, ← hv']; rfl⟩

theorem w756613.w923869 {I : Type*} {l : Filter I} {M : I → v747052.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, v747052.v556251 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : w756613 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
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
  obtain ⟨w, rfl⟩ := (v747052.w074639 _ S).1 hS
  obtain ⟨w', rfl⟩ := (v747052.w074639 _ T).1 hT
  obtain ⟨v, w573381⟩ := w756613.w176110 Subtype.val w
  obtain ⟨v', hv'⟩ := w756613.w176110 Subtype.val w'
  obtain ⟨q, hq⟩ := w756613.w348640 v v'
  have e := w756613.w923869 c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := w756613.w923869 c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, w322504.w553964 (M := M i) (q.eval (U i)) = w322504.w553964 (v.eval (U i)) * w322504.w553964 (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, w573381, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, w573381, hv'] at this

end w357961
