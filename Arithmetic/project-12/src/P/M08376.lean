import P.M26573

noncomputable section
namespace w439130.w057554
open w439130.w469703 Classical
namespace w526362

theorem w045843 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (_hF : v078632 D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (w558414 A base T j) :=
  w046217 A base T hb hT j

section w198344
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : v420879 l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev w091329 (P : ∀ j : J, w558414 A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def w938601 (P : ∀ j : J, w558414 A base T j) : w091329 P → v895175 p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev w686077 (P : ∀ j : J, w558414 A base T j) : Type := Σ v : w091329 P, (w938601 P v).Dir

def w147498 (P : ∀ j : J, w558414 A base T j) (e : Σ x, (A.S x).Dir) : w686077 P := ⟨Sum.inl e.1, e.2⟩

def v602423 (P : ∀ j : J, w558414 A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : w686077 P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def w425972 (P : ∀ j : J, w558414 A base T j) : w686077 P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.w156992 ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def w094373 (P : ∀ j : J, w558414 A base T j) (e e' : w686077 P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = v602423 P j a ∧ e' = v602423 P j b) ∨
  ∃ j x b, A.w156992 x = (j.1, b) ∧ ((e = w147498 P x ∧ e' = v602423 P j ((P j).port b)) ∨
    (e = v602423 P j ((P j).port b) ∧ e' = w147498 P x))

def w052081 (P : ∀ j : J, w558414 A base T j) : w091329 P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def w428100 (P : ∀ j : J, w558414 A base T j) : ∀ v : w091329 P, Bool → (w938601 P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).w694462 y.2 b

def w021137 (P : ∀ j : J, w558414 A base T j) : ∀ v : w091329 P, (w938601 P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def w971302 (P : ∀ j : J, w558414 A base T j) (N : ℕ) : w091329 P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem v569708 (P : ∀ j : J, w558414 A base T j) (w513829 : J.Finite)
    (w815496 : ∀ e : Σ x, (A.S x).Dir, A.v977017 ((A.w156992 e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.w156992 e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.w156992 e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.w156992 e).1 ≠ 0 → v949032 (A.S e.1) e.2)
    (w559697 : ∀ e : Σ x, (A.S x).Dir, (A.w156992 e).1 ∉ J →
      A.w682111 base ((A.w156992 e).1, 0) ((A.S e.1).w e.2))
    (w629422 : ∀ j, A.c j ≠ 0 → j ∈ J)
    (w015246 : ∀ j a, w231743 (A.c j) a → (∃ g ∈ base, w875373 ((A.H j).u a g) ≠ 0) → j ∈ J)
    (w579418 : ∀ g h, D (g / h) ≠ 0 → ∃ i a, w231743 (A.c i) a ∧ 0 < w875373 ((A.H i).u a (g / h)) ∧
      (w875373 ((A.H i).u a g) ≠ 0 ∨ w875373 ((A.H i).u a h) ≠ 0)) :
    Nonempty (v394223 A base T) := by
  classical
  have := A.finite
  have : Finite J := w513829.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', w094373 P e e' → w094373 P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : w091329 P → w091329 P → Prop := fun y z => ∃ d d', w094373 P ⟨y, d⟩ ⟨z, d'⟩
  have w096488 : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (w096488 _ _ hbc)).trans ih
  have w347990 : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : w091329 P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have w750333 : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.w156992 x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have w296073 : ∀ e : Σ x, (A.S x).Dir, A.c (A.w156992 e).1 = 0 → (A.w156992 e).2 = true := by
    intro e he
    by_contra w713276
    exact (A.germ e).1.1 (by simpa using w713276) he
  have w278961 : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : w091329 P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', w223204⟩
    by_cases hi : (A.w156992 ⟨y, d⟩).1 ∈ J
    · have h1 := w750333 ⟨y, d⟩ ⟨_, hi⟩ (A.w156992 ⟨y, d⟩).2 rfl
      have h2 := w750333 ⟨y', d'⟩ ⟨_, hi⟩ (A.w156992 ⟨y', d'⟩).2 (Prod.ext w223204.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((w347990 _ _ _).trans (Relation.ReflTransGen.single (w096488 _ _ h2)))
    · have hc : A.c (A.w156992 ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (w629422 _ h)
      have hc' : A.c (A.w156992 ⟨y', d'⟩).1 = 0 := by rw [← w223204]; exact hc
      have he : A.w156992 ⟨y, d⟩ = A.w156992 ⟨y', d'⟩ := Prod.ext w223204 (by rw [w296073 _ hc, w296073 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : w091329 P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact w278961 x
    · obtain ⟨e, he⟩ := A.w069986 j.1 true (fun h => by cases h)
      exact (w278961 e.1).trans ((Relation.ReflTransGen.single (w750333 e j true he)).trans (w347990 _ _ _))
  refine ⟨{
    V := w091329 P
    finite := inferInstance
    root := Sum.inl A.root
    S := w938601 P
    src := w425972 P
    w617739 := ?w617739
    Edge := w094373 P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := w052081 P
    up := w021137 P
    w694462 := w428100 P
    height := w971302 P N
    side := ?side
    w476332 := ?w476332
    full := ?full
    marks := ?marks }⟩
  case w617739 =>
    rintro ⟨x | y, d⟩
    · exact ⟨(w815496 ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (w815496 ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).w617739 ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.w156992 ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨v602423 P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.w156992 ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.w156992 ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (w559697 ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', w681963⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨v602423 P j e', Or.inl ⟨j, ⟨y, d⟩, e', w681963, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.w069986 j.1 b hb
        refine Or.inl ⟨w147498 P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show v602423 P j ⟨y, d⟩ = v602423 P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : w425972 P (w147498 P x) = (j.1, 0) := by
        show ((A.w156992 x).1, 0) = _
        rw [hx]
      have hs' : w425972 P (v602423 P j ((P j).port b)) = (j.1, 0) := (P j).w156663 b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : w425972 P (w147498 P x) = (j.1, 0) := by
        show ((A.w156992 x).1, 0) = _
        rw [hx]
      have hs' : w425972 P (v602423 P j ((P j).port b)) = (j.1, 0) := (P j).w156663 b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact w645388 ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).w690122 b hg.1 with ⟨hnc, w974735⟩ | ⟨hc, w734129, -, -, -⟩
      · exact Or.inl ⟨hnc, w974735, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.w156992 x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (w815496 x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, w734129, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).w690122 b hg.1 with ⟨hnc, w974735⟩ | ⟨-, w734129, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, w974735⟩)
      · have hs' : w425972 P (v602423 P j ((P j).port b)) = (j.1, 0) := (P j).w156663 b
        refine Or.inr (Or.inr ⟨w734129, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case w476332 =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).w476332 y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, w574403⟩ := w579418 g h hD
    have hi : i ∈ J := w015246 i a ha (w574403.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := w015246 i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨v602423 P ⟨i, hi⟩ e, hs, hE⟩

end w198344

theorem w213967 : w790453 := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, w231743 (A.c j) a ∧ ∃ g ∈ base, w875373 ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (w558414 A base T j) := fun j => w045843 A hF base T hb hT j
  refine v569708 (J := J) (fun j => Classical.choice (hP j)) (w944395 A base hb)
    (fun e => w961556 A _ _ _ (A.germ e).1) (fun e hc => w168223 A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => w423653 A hF g h hD)
  intro e he
  have hc : A.c (A.w156992 e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, w231743 (A.c (A.w156992 e).1) a → ∀ g ∈ base, w875373 ((A.H (A.w156992 e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.w156992 e).2 = true := by
    by_contra w713276
    exact hg.1 (by simpa using w713276) hc
  rw [hb'] at hg
  exact w452646 A base _ hc hz _ hg

end w526362

theorem w526362 : w790453 := by
  exact w526362.w213967

end w439130.w057554
