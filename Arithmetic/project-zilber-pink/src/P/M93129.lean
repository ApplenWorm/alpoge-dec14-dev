import P.M18852
set_option autoImplicit false
namespace v805736.w446365
open Set w810138.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def v874007 (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, w061664 X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : v748001 a Λ X 𝓕 𝓕') (n1 : w966260) (n : w937705 X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = w810138.F.v609327 a ⊤ S)
  (w624511 : w755641 X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 w624511
theorem v748001.w309973 {W : Set A} (w : w989219 X 𝓕 W) :
    w316019 X 𝓕' (fun S => ∃ i, T' i S) (w810138.F.v609327 a ⊤ W) = w316019 X 𝓕 (fun S => ∃ i, T i S) W :=
  w563542 c.cl n1 n c.act c.w590779 (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) w624511 w
theorem v748001.w063360 (h : ∀ V, w989219 X 𝓕 V → v874007 X 𝓕 T V) (V' : Set A) (v' : w989219 X 𝓕' V') :
    v874007 X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := w338638 c.cl n1 n c.act c.w590779 v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨w247127, w187560, w850106⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := w005625 c.cl n1 n c.act c.w590779 w247127 v.1 w187560
  obtain ⟨i, hi, S, b, ⟨-, w747348⟩, w583709⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.w309973 n1 n t1 t2 w624511 w, ← c.w309973 n1 n t1 t2 w624511 z]
    exact w850106 _ (c.v121055 z) (w014546 n1 n c.act c.w590779 w z y) (w081381 x)⟩
  have w462446 := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, w462446, ⟨⟨i, w462446⟩, w081381 w747348⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (w624511.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := w037154 n1 n c.w590779 w r' ((w997941 c.act (w253824 w.1)).trans q)
  exact (w081381 (w583709 ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (w050791 c.act t (w253824 r')).subset
theorem v748001.w435874 (h : ∀ V, w989219 X 𝓕' V → v874007 X 𝓕' T' V) (V₀ : Set A) (v₀ : w989219 X 𝓕 V₀) :
    v874007 X 𝓕 T V₀ := by
  by_contra w757149
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | w989219 X 𝓕 V ∧ ¬ v874007 X 𝓕 T V} ⟨V₀, v₀, w757149⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have w833695 := fun {W} (w : w989219 X 𝓕 W) => w997941 c.act (w253824 w.1)
  have w309973 := fun {W} (w : w989219 X 𝓕 W) => c.w309973 n1 n t1 t2 w624511 w
  have := c.fin
  obtain ⟨𝒰, u1, w780697⟩ := h _ (c.v121055 v)
  choose τ hτ using t1
  have f := ((c.w590779 V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => w989219 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : v874007 X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨w247127, w187560, w850106⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, w747348, w583709⟩ := hW
    obtain ⟨w456038, w475049⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, w303567, w824431⟩ := (un _ w456038 fun _ u => u.1.1.1).2 W w247127 ((subset_inter w187560 w747348).trans w475049.subset)
    have w353047 := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, w583709⟩ w303567)
    exact (f2 V₁ w353047 W ⟨w247127, w824431, fun W' x y z => w850106 W' x y (z.trans (w303567.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion w353047 u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := w780697 _ ⟨c.v121055 w247127, w081381 w187560, fun W' x y z => by
    obtain ⟨Y, w223984, y2, rfl⟩ := w005625 c.cl n1 n c.act c.w590779 x v.1 z
    obtain ⟨γ, t, b⟩ := w037154 n1 n c.w590779 w247127 w223984.1 ((w833695 w247127).trans y.1)
    have w501625 := w357232 c.act c.w590779 t w223984
    have e := w050791 c.act t (w253824 w223984.1)
    have w747348 : a γ '' V ⊆ V := c.strict n.wf v.1 (w357232 c.act c.w590779 t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, w309973 w247127, w309973 w501625]
    exact w850106 _ w501625 ⟨b, fun l => y.2 (e.superset.trans (w081381 l))⟩ ((image_mono y2).trans w747348)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := w624511.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := w037154 n1 n c.w590779 w247127 r'.1 ((w833695 w247127).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, w747348⟩, w583709⟩ := w624511.2 W w247127
  have l := w583709 ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, w747348⟩, w583709⟩
  rw [l.antisymm (c.strict n.wf (w624511.1 S ⟨k, s⟩).1 (w357232 c.act c.w590779 t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, w081381 w747348⟩ ⟨γ, t, x, u, e.symm⟩), ← c.v651521 r'.1]
  exact hτ j _ R r

end v805736.w446365
