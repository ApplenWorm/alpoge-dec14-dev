import P.M94682

noncomputable section

namespace w439130.w618655.w696968

open scoped Classical

variable {P P' : Type} [v074912 P] [v074912 P'] {V : P → Type} {V' : P' → Type}

def w876644 {ρ : P' → P} (h : w733139 ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((w289150.v929462 P').v952775 V') ((w289150.v929462 P).v952775 V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem w341449 {R} (d : w065599 V R) {ρ : P' → P} (h : w733139 ρ) (e : ∀ π, V (ρ π) → V' π) :
    w065599 V' fun π y => R (ρ π) (y ∘ e π) := v282432.pull d (w876644 h e)

theorem w623608 (D : w081967) (T : w285275) {V' : P → Type} {φ} (h : w851393 V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : w065599 V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := w289150.v929462 P) V').v601682 (.v419109 _) c) (h.w780666.pull (w876644 .id' e))

theorem w422327 (D : w081967) {R} (d : w065599 V R) {Γ : w289150} {ρ : Γ.P → P} (h : w733139 ρ) {a}
    (ha : w431947 Γ (fun π => V (ρ π)) a) : v282432 Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (v282432.pull d (Hom.v952775 (Γ := w289150.v929462 P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem w031553 (D : w081967) (T : w285275) {R} (d : w065599 V R) {I S} (h : w577411 V I S) :
    w065599 I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : w065599 (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    w623608 D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : w065599 (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.w342952 (Γ := (w289150.v929462 P).v952775 fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      v282432.pull (Γ := ((w289150.v929462 P).v952775 fun π => V π ⊕ I π).v498322 I) g (ρ.tov167553 j)
  refine D.w922488 (Γ := (w289150.v929462 P).v952775 I) fun Γ' ρ a ha => D.and (w422327 D d ρ.w050328 ha) ?_
  exact w422327 D g' ρ.w050328 (T.elim ha ((D.var (Γ := w289150.v929462 P) I).pull ρ))

theorem map {I S} (h : w577411 V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem v255836 {I S} (h : w577411 V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end w439130.w618655.w696968
