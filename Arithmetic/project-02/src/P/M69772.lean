import P.M33554
noncomputable section
namespace w439130.w618655.w054604
open w439130.w618655 MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem w628078 {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.w618655.v992012 g p) : w467944 p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem w917768 (p : MvPolynomial σ ℤ) : V.w618655.v992012 (w467944 p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem w719496 {P : Type} [v074912 P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : w733139 g)
    (h : ∀ π, V.w618655.v992012 (g π) (p π)) : w733139 fun π => w467944 (p π) :=
  (hg.add ((w733139.const 2).pow hg)).v558824 fun π => w628078 (h π)

variable (w384032 : V.w618655.w450958)
include w384032

theorem w664486 {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.w618655.v992012 g P) : V.w618655.v992012 g' P :=
  (w384032 σ σ g g' P P).1 le h
theorem w034423 (i : σ) : V.w618655.v992012 1 (X i : MvPolynomial σ ℤ) := (w384032 σ σ 0 0 0 0).2.2.1 i
theorem w932599 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.w618655.v992012 g (C m : MvPolynomial σ ℤ) :=
  (w384032 σ σ g g 0 0).2.2.2.1 m h
theorem w960872 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.w618655.v992012 g P) : V.w618655.v992012 g (-P) :=
  (w384032 σ σ g g P P).2.2.2.2.1 h
theorem w821785 {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.w618655.v992012 g P) (h' : V.w618655.v992012 g Q) :
    V.w618655.v992012 (g + 1) (P + Q) := (w384032 σ σ g g P Q).2.2.2.2.2.1 h h'
theorem w774988 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.w618655.v992012 g P) (k : ℕ) : V.w618655.v992012 (k * g) (P ^ k) :=
  (w384032 σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem w353119 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.w618655.v992012 g P) (f : σ → τ) :
    V.w618655.v992012 g (rename f P) := (w384032 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem w289649 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.w618655.v992012 g (f i)) :
    V.w618655.v992012 (g + s.card) (∑ i ∈ s, f i) := ((w384032 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem w550599 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.w618655.v992012 g (f i)) :
    V.w618655.v992012 (s.card * g) (∏ i ∈ s, f i) := ((w384032 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem w737948 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.w618655.v992012 g (M i j)) : V.w618655.v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (w384032 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem w550190 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : w027625 b R) (le : b ≤ b') : w027625 b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : w289150}

theorem w640446 {φ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) : w431947 Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.v866576 Γ _)

theorem w233480 {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : w431947 Γ W a) (h' : w431947 Γ W' a') :
    w431947 Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.v656763
  obtain ⟨B', hB', hle'⟩ := hc'.v656763
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (w733139.v754757 w733139.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, w550190 d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, w550190 d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (w384032 : V.w618655.w450958) (D : w081967)

include D in
theorem w608793 : w537421 (Γ.v952775 fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).v601682 (Hom.v419109 _) fun _ => ()

include D in
theorem w465096 {φ ψ : ∀ π, Γ.X π → ℂ} (h : w537421 Γ φ) (h' : w537421 Γ ψ) : v282432 Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (w640446 h)

include D in
theorem w664662 {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), w537421 Γ' a →
    v282432 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : w537421 Γ φ :=
  h _ (Hom.w642841 Γ fun _ => Unit) (fun _ x => x.2 ()) (w608793 D)

include w384032 D in
theorem w053247 {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : w733139 fun π => w467944 (p π)) (ha : w431947 Γ W a) : w537421 Γ fun π x => aeval (a π x) (p π) := by
  have hq : w733139 fun π => w467944 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    w719496 (g := fun π => max 1 (w467944 (p π)) + 1) (((w733139.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact w821785 w384032 (w664486 w384032 (le_max_left _ _) (w034423 w384032 _))
        (w960872 w384032 (w353119 w384032 (w664486 w384032 (le_max_right _ _) (w917768 _)) _))
  have hz : v282432 ((Γ.v952775 fun _ => Unit).v952775 fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : w431947 (Γ.v952775 fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    w233480 (D.var fun _ => Unit) (ha.pull (Hom.w642841 Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.v952775 fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include w384032 D in
theorem w201411 {m : Γ.P → ℤ} (hm : w733139 m) : w537421 Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (w719496 (g := fun π => max 1 (m π).natAbs + 1) (((w733139.const 1).max hm.v813651).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact w821785 w384032 (w664486 w384032 (le_max_left _ _) (w034423 w384032 _))
        (w960872 w384032 (w932599 w384032 _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end w439130.w618655.w054604
