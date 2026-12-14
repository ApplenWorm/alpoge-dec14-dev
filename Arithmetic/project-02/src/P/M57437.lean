import P.M14113
noncomputable section
namespace w439130.w618655.w155241
open w439130.w618655 MvPolynomial w824234 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem w072181 (L : w088453 G) {Γ : w289150} (p : Γ.P → Prop) : v282432 Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem w940758 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R : ∀ π, Γ.X π → Prop} (h : v282432 Γ R) :
    v282432 Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem w015627 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R S : ∀ π, Γ.X π → Prop} (h : v282432 Γ R) (h' : v282432 Γ S) :
    v282432 Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, w215393 L (w550190 d (le_max_left _ _)) (w550190 d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem w818596 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R S : ∀ π, Γ.X π → Prop} (h : v282432 Γ R) (h' : v282432 Γ S) :
    v282432 Γ fun π x => R π x ∨ S π x :=
  (w940758 hG L (w015627 hG L (w940758 hG L h) (w940758 hG L h'))).congr fun _ _ => by tauto

theorem w521186 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R S : ∀ π, Γ.X π → Prop} (h : v282432 Γ R) (h' : v282432 Γ S) :
    v282432 Γ fun π x => R π x → S π x :=
  (w818596 hG L (w940758 hG L h) h').congr fun _ _ => by tauto

theorem w858054 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R S : ∀ π, Γ.X π → Prop} (h : v282432 Γ R) (h' : v282432 Γ S) :
    v282432 Γ fun π x => R π x ↔ S π x :=
  (w015627 hG L (w521186 hG L h h') (w521186 hG L h' h)).congr fun _ _ => by tauto

theorem w679653 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (w513829 : w133511 J) (h : v282432 (Γ.v498322 J) fun p x => R p.1 x p.2) : v282432 Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.v656763
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max w513829.2), fun π => ?_⟩
  have := w513829.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    w550190 (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem w450200 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (w513829 : w133511 J) (h : v282432 (Γ.v498322 J) fun p x => R p.1 x p.2) : v282432 Γ fun π x => ∃ j, R π x j :=
  (w940758 hG L (w679653 hG L w513829 (w940758 hG L h))).congr fun _ _ => not_forall_not.symm

theorem w743064 {P : Type} [v074912 P] {n : P → ℕ} (hn : w733139 n) :
    w733139 fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (w733139.v754757 w733139.id')).v558824 fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem w593976 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : w733139 n)
    (h : v282432 (Γ.v498322 fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : v282432 Γ fun π x => ∀ j ≤ n π, R π x j :=
  (w679653 hG L (w133511.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem w357973 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : w733139 n)
    (h : v282432 (Γ.v498322 fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : v282432 Γ fun π x => ∃ j ≤ n π, R π x j :=
  (w450200 hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (w133511.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem w533542 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : v282432 (Γ.v952775 W) fun π x => ∃ a, r π x.1 a x.2) (h2 : v282432 (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    v282432 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨w588463, d1, e1⟩ := h1 π
  obtain ⟨w678882, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, w588463 (Sum.elim y w) ∧ w678882 (Sum.elim y w),
    L.ex _ _ _ _ (w215393 L (w550190 d1 (le_max_left _ _)) (w550190 d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, w503105⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 w503105⟩

theorem w140629 {Γ : w289150} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : v282432 (Γ.v952775 W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : v282432 (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨w588463, d1, e1⟩ := h π
  exact ⟨w588463, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem w118133 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : v282432 (Γ.v952775 W) fun π x => R π x.1 x.2) : v282432 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem w544195 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : v282432 (Γ.v952775 W) fun π x => R π x.1 x.2) : v282432 Γ fun π x => ∀ a, R π x a :=
  (w940758 hG L (w118133 hG L (w940758 hG L h))).congr fun _ _ => not_exists_not.symm

theorem w781793 (L : w088453 G) {Γ : w289150} (W : Γ.P → Type) : w431947 (Γ.v952775 W) W fun _ x => x.2 :=
  ⟨fun _ => G (w467944 (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), w065416 L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem w269546 (L : w088453 G) {Γ : w289150} : w537421 (Γ.v952775 fun _ => Unit) fun _ x => x.2 () :=
  (w781793 L (Γ := Γ) fun _ => Unit).v601682 (.v419109 _) fun _ => ()

theorem w281154 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : v282432 (Γ.v952775 fun _ => Unit) fun π x => R π x.1 (x.2 ())) : v282432 Γ fun π x => ∃ a, R π x a :=
  (w118133 hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem w523538 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : v282432 (Γ.v952775 fun _ => Unit) fun π x => R π x.1 (x.2 ())) : v282432 Γ fun π x => ∀ a, R π x a :=
  (w940758 hG L (w281154 hG L (w940758 hG L h))).congr fun _ _ => not_exists_not.symm

theorem w443779 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : w733139 fun π => w467944 (p π)) : v282432 (Γ.v952775 W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (w467944 (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).w876644 Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end w439130.w618655.w155241
