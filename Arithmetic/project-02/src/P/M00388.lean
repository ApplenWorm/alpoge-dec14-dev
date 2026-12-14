import P.M57437
noncomputable section
namespace w439130.w618655.w155241
open w439130.w618655 MvPolynomial w824234 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem w066531 (hG : w733139 G) (L : w088453 G) (SL : w064238) {Γ : w289150} {W : Γ.P → Type}
    {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a : ∀ π, Γ.X π → W π → ℂ}
    (h : v282432 (Γ.v952775 W) fun π x => R π x.1 x.2) (ha : w431947 Γ W a) : v282432 Γ fun π x => R π x (a π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, ha⟩ := ha
  obtain ⟨d', hd', le⟩ := hd.v656763
  have hb : w733139 fun π => max (max (G 0) (d' π)) (c π) := ((w733139.const _).max hd').max hc
  refine ⟨fun π => G (G (max (G (max (max (G 0) (d' π)) (c π))) (c π) + 2)),
    hG.comp (hG.comp (((hG.comp hb).max hc).add (.const 2))), fun π => ?_⟩
  obtain ⟨w588463, ⟨E, v, hE, hR1⟩, e1⟩ := h π
  choose T w277076 eT using fun j : W π => ha ⟨π, j⟩
  have hQ : w027625 (G (max (max (G 0) (d' π)) (c π))) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ∀ i, w965502 v T i y :=
    L.all _ _ _ _ (by simp) fun i => w549569 L (fun j => w550190 (w277076 j)
      (le_max_of_le_left (le_max_of_le_right (le π j)))) (le_max_of_le_left (le_max_left _ _)) i
  have hS : w027625 (c π) fun y : Γ.V π ⊕ Fin (c π) → ℂ => v922859 E fun i => (v036057 (c π) v i).elim 0 y :=
    ⟨E, v036057 (c π) v, hE, fun _ => Iff.rfl⟩
  refine ⟨fun y => ∃ u : Fin (c π) → ℂ, (∀ i, w965502 v T i (Sum.elim y u)) ∧
      v922859 E fun i => (v036057 (c π) v i).elim 0 (Sum.elim y u),
    L.ex _ _ _ _ (w215393 L (w550190 hQ (le_max_left _ _)) (w550190 hS (le_max_right _ _))), fun x y hr => ?_⟩
  have key : ∀ (j : W π) (t : ℂ), T j (Sum.elim y fun _ => t) ↔ t = a π x j := fun j t =>
    (eT j (x, fun _ => t) (Sum.elim y fun _ => t) ⟨hr, rfl⟩).symm
  refine (e1 (x, a π x) (Sum.elim y (a π x)) ⟨hr, rfl⟩).trans ((hR1 _).trans ?_)
  constructor
  · intro hs
    refine ⟨fun i => (v i).elim 0 (Sum.elim (fun _ => 0) (a π x)), fun i => w264781 fun j w573381 =>
      (key j _).2 (by simp [w573381]), SL.w305471 E _ _ (fun i hi =>
        (w629807 (lt_of_lt_of_le hi hE) fun j w573381 => by simp [w573381]).symm) hs⟩
  · rintro ⟨u, hw, hs⟩
    refine SL.w305471 E _ _ (fun i hi => w629807 (lt_of_lt_of_le hi hE) fun j w573381 => ?_) hs
    exact (key j _).1 ((w748274 (i := ⟨i, lt_of_lt_of_le hi hE⟩) w573381).1 (hw _))

theorem w888187 (w177507 : w799279) {P : Type} [v074912 P] {V : P → Type} {R : ∀ π, (V π → ℂ) → Prop} (h : w065599 V R)
    (π : P) (y y' : V π → ℂ) (hs : w694117 y y') (hy : R π y) : R π y' := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨R', ⟨E, v, -, hR'⟩, e⟩ := h π
  have key : ∀ z : V π → ℂ, R π z ↔ v922859 E fun i => (v i).elim 0 (Sum.elim Empty.elim z) := fun z =>
    (e (PUnit.unit, z) (Sum.elim Empty.elim z) ⟨trivial, rfl⟩).trans (hR' _)
  have hf : ∀ z : V π → ℂ, (fun i => (v i).elim 0 (Sum.elim Empty.elim z)) =
      fun i => aeval z ((v i).elim 0 (Sum.elim Empty.elim X : Empty ⊕ V π → MvPolynomial (V π) ℤ)) := by
    intro z
    funext i
    cases v i with
    | none => simp
    | some s =>
      cases s with
      | inl k => exact k.elim
      | inr k => simp
  refine (key y').2 (w177507.shadow E _ _ (fun p => ?_) ((key y).1 hy))
  rw [hf y, hf y', ← aeval_bind₁, ← aeval_bind₁]
  exact hs _

abbrev v632374 {Γ : w289150} (R : ∀ π, Γ.X π → Prop) : w289150 :=
  Γ.ext (fun π x => ULift.{1} (PLift (R π x))) (fun _ => Empty) (fun _ _ _ _ => True)
    fun _ _ _ => ⟨fun e => e.elim, trivial⟩

theorem w173983 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R : ∀ π, Γ.X π → Prop} (hR : v282432 Γ R)
    {S : ∀ π x, R π x → Prop} (h : v282432 (v632374 R) fun π x => S π x.1 x.2.down.down) :
    v282432 Γ fun π x => ∃ h, S π x h :=
  (w533542 hG L (R := fun π x a => S π x a.down.down) ((hR.pull (.w642841 Γ _)).congr fun _ _ =>
      ⟨fun ⟨a, _⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩, trivial⟩⟩) h).congr fun _ _ =>
    ⟨fun ⟨h, hs⟩ => ⟨⟨⟨h⟩⟩, hs⟩, fun ⟨a, hs⟩ => ⟨a.down.down, hs⟩⟩

theorem w424803 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R : ∀ π, Γ.X π → Prop} {S : ∀ π x, R π x → Prop}
    (hR : v282432 Γ R) (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)),
      v282432 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) : v282432 Γ fun π x => ∃ h, S π x h :=
  w173983 hG L hR (h _ (.w974621 _ _ _ _ _) fun _ x => x.2.down.down)

theorem w037660 (hG : w733139 G) (L : w088453 G) {Γ : w289150} {R S : ∀ π, Γ.X π → Prop} (hR : v282432 Γ R)
    (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ), (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) →
      v282432 Γ' fun π x => S (ρ.par π) (ρ.pt x)) : v282432 Γ fun π x => R π x ∧ S π x :=
  (w173983 hG L (S := fun π x _ => S π x) hR (h _ (.w974621 _ _ _ _ _) fun _ x => x.2.down.down)).congr
    fun _ _ => ⟨fun ⟨h, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨h, hs⟩⟩

end w439130.w618655.w155241
