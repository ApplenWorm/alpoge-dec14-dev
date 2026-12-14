import P.M71395
noncomputable section
namespace w439130.w618655.w529554
open w902588

abbrev w207828 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → w877358 ℂ (C π x).K)

abbrev w863079 (Γ : w289150) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def v780494 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, w207828 Γ C W π x → (w863079 Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : w877358 ℂ (C π x).K),
    Q.v494659 1 ((C π x).v602622 (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem w310799 (fd : w050295) (rep : v208099) {Γ : w289150} {C : ∀ π, Γ.X π → w523303}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).w943908 (n π))
    (hg : ∀ π x, w236986 ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, v780494 Γ C W (fun π => w833574 (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ w885804 : Bool × ℕ × ℕ → ℂ, ∀ Q : w877358 ℂ (C π x).K,
      Q.v494659 1 ((C π x).v602622 (w833574 (g π) (n π)) w885804) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨w885804, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (w833574 (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨w885804, hf⟩
  choose w885804 hyw using this
  exact ⟨fun p => w885804 p.1 p.2, hyw⟩

abbrev w686077 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, v780494 Γ C W D π x a y) : w289150 :=
  Γ.ext (w207828 Γ C W) (w863079 Γ W) (v780494 Γ C W D) h

abbrev w979360 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, v780494 Γ C W D π x a y) : w289150 :=
  (((Γ.v498322 W).v284890).v952775 fun _ => Bool × ℕ × ℕ).ext (fun p x => w207828 Γ C W p.1.1 x.1)
    (fun p => w863079 Γ W p.1.1) (fun p x a y => v780494 Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def w927194 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, v780494 Γ C W D π x a y) :
    Hom ((((w686077 Γ C W D h).v498322 W).v284890).v952775 fun _ => Bool × ℕ × ℕ) (w979360 Γ C W D h) :=
  ⟨fun p => p, w733139.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev w400965 (Γ : w289150) (W : Γ.P → Type) : w289150 := ((Γ.v498322 W).v284890).v952775 fun _ => Bool × ℕ × ℕ

abbrev w352017 (Γ : w289150) (W : Γ.P → Type) : (w400965 Γ W).P → Type := fun p => w863079 Γ W p.1.1

abbrev w873201 (Γ : w289150) (W : Γ.P → Type) : Hom ((w400965 Γ W).v952775 (w352017 Γ W)) Γ :=
  (Hom.w642841 _ _).trans ((Hom.w642841 _ _).trans ((Hom.v509348 _).trans (Hom.v866576 Γ W)))

theorem w793060 (dl : w081967) (w344057 : w285275) (rel : v425403) (kl : w123192) {Γ : w289150}
    {C : ∀ π, Γ.X π → w523303} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : w628217 Γ C) (w757562 : w733139 D)
    (h : ∀ π x a, ∃ y, v780494 Γ C W D π x a y) :
    w960550 (w686077 Γ C W D h) ((Hom.w974621 Γ _ _ _ h).v539520 C) W fun π x => ULift.down x.2 := by
  have E := dl.w620906 (Γ := w400965 Γ W)
    (Y := fun p x => w207828 Γ C W p.1.1 x.1) (W := w352017 Γ W)
    (r := fun p x a y => v780494 Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).v494659 1 ((C p.1.1 x.1).v602622 p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).v602622 (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).v602622 p.2 x.2)) ?_ ?_
  · exact v282432.pull E (w927194 Γ C W D h)
  · have hc0 := hc.pull (w873201 Γ W)
    have hu := kl.el hc0 (w757562.comp (w873201 Γ W).w050328)
      (w956036 (V := fun _ => Bool × ℕ × ℕ) (dl.var (w352017 Γ W)) fun p m => (p.1.2, m))
    have w573381 := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (w733139.snd w733139.id')
      ((dl.var (Γ := (Γ.v498322 W).v284890) fun _ => Bool × ℕ × ℕ).pull (Hom.w642841 (w400965 Γ W) (w352017 Γ W)))
    exact w515006 dl w344057 rel kl hc0 hu w573381
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, w573381⟩ => (hr _ _).1 hQ ▸ w573381⟩

end w439130.w618655.w529554
