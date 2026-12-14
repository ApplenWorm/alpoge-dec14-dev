import P.M59887

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w474055
open Set w810138.F v805736.w446365

theorem w361913 {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {w060384 w203621 : Set A → Prop}
variable (a V) in
def w344057 (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def w730013 (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, w344057 a V q
variable (c : v748001 a Λ X 𝓕 𝓕')
include c
theorem v037707 (v : w810138.F.v556251 X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ w730013 a V {q : G ⧸ Λ | W ⊆ w344057 a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have w150603 : ∀ q : G ⧸ Λ, W ⊆ w344057 a V q → a γ '' Y ⊆ w344057 a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, w344057, c.v651521 v, smul_eq_mul, c.mul _ _ (w253824 v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : w344057 a V ((1 : G) : G ⧸ Λ) = V := (c.v651521 v 1).trans ((image_congr fun x u => (c.act x (w253824 v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ w344057 a V q} {q : G ⧸ Λ | W ⊆ w344057 a V q} := fun q u => b.trans (w150603 q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (w150603 q u).trans ((congrArg (w344057 a V) f).trans o).subset
variable (n1 : w966260) (n : w937705 X 𝓕) (w309973 : ∀ {W}, w810138.F.w989219 X 𝓕 W → w810138.F.w316019 X 𝓕' w203621 (v609327 a ⊤ W) = w810138.F.w316019 X 𝓕 w060384 W)
include n1 n
theorem w118672 (w : w810138.F.w989219 X 𝓕 W) (y : w810138.F.w989219 X 𝓕 Y) (e : v609327 a ⊤ Y = v609327 a ⊤ W) : ∃ q : G ⧸ Λ, w344057 a Y q = W := by
  obtain ⟨δ, t, l⟩ := w037154 n1 n c.w590779 w y.1 ((w997941 c.act (w253824 w.1)).trans e.superset)
  refine ⟨δ, (c.v651521 y.1 δ).trans ((c.strict n.wf w.1 (w357232 c.act c.w590779 t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include w309973
theorem w807418 (v : w810138.F.v556251 X 𝓕' V) (w : w810138.F.w061664 X 𝓕' w203621 V W) : ∃ Y, w810138.F.w061664 X 𝓕 w060384 V Y ∧ v609327 a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := w338638 c.cl n1 n c.act c.w590779 w.1
  refine ⟨Y, ⟨y, (w997941 c.act (w253824 y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← w309973 y, ← w309973 z]
  exact w.2.2 _ (c.v121055 z) (w014546 n1 n c.act c.w590779 y z l) ((w081381 u).trans ((c.cl V).1 v).2.subset)
theorem up (v : w810138.F.v556251 X 𝓕 V) (v' : w810138.F.v556251 X 𝓕 (w730013 a V {q : G ⧸ Λ | W ⊆ w344057 a V q})) (w : w810138.F.w061664 X 𝓕 w060384 V W) :
    w810138.F.w061664 X 𝓕' w203621 (v609327 a ⊤ (w730013 a V {q : G ⧸ Λ | W ⊆ w344057 a V q})) (v609327 a ⊤ W) := by
  refine ⟨c.v121055 w.1, w081381 (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, w223984, y2, rfl⟩ := w005625 c.cl n1 n c.act c.w590779 x v' z
  obtain ⟨γ, t, b⟩ := w037154 n1 n c.w590779 w.1 w223984.1 ((w997941 c.act (w253824 w.1.1)).trans y.1)
  have w501625 := w357232 c.act c.w590779 t w223984
  have e := w050791 c.act t (w253824 w223984.1)
  rw [← e, w309973 w.1, w309973 w501625]
  exact w.2.2 _ w501625 ⟨b, fun l => y.2 (e.superset.trans (w081381 l))⟩ (v037707 c v w.2.1 b y2)

omit c n1 n w309973 in
theorem w511153 : w781935 := fun n1 A G _ a Λ X 𝓕 𝓕' w060384 w203621 c n s1 s2 w624511 => by
  have w309973 := fun {W} (w : w810138.F.w989219 X 𝓕 W) => w563542 c.cl n1 n c.act c.w590779 (fun S u γ _ => s1 S u γ) s2 w624511 w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => w807418 c n1 n w309973 v) (encard_image_le (v609327 a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : w810138.F.w989219 X 𝓕' W) => w338638 c.cl n1 n c.act c.w590779 w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), w730013 a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [w730013, biInter_empty, inter_univ]
    | insert _ _ ih => rw [w730013, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine w361913 (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => w344057 a (rep W) i.2) '' {W | w810138.F.w061664 X 𝓕' w203621 (v609327 a ⊤ (w730013 a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := w118672 c n1 n w.1 (r1 _ (c.v121055 w.1)) (r2 _ (c.v121055 w.1))
  exact ⟨(_, q), _, up c n1 n w309973 (k V v).1 (k _ (m _)).1 w, e⟩

end w581521.v405338.w474055
