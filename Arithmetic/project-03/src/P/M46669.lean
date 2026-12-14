module
public import P.M93282
public import P.M05803

@[expose] public section

noncomputable section

namespace w439130.w611278.v276569

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def w235675 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ}) => F s τ.1)

def w317447 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    w935068 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => w667951 M τ c) (Sum.elim (fun f τ => w593078 M τ f) E)

def w207365 (g M : ℕ) (w278660 : ε → ℕ) : w935068 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => w277345 g) w278660)

abbrev w798904 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  w235675 (w317447 M E)

abbrev w592864 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ w798904 M E

def w944295 (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (w278660 : ε → ℕ) : Prop :=
  ∃ _ : (w798904 M E).IsPrime,
    (∀ P ∈ w798904 M E, ∀ m,
      weightedHomogeneousComponent (w207365 g M w278660) m P ∈ w798904 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ w798904 M E) ∧
    (∀ s, ContinuousOn (w317447 M E s) {τ | w137641 τ}) ∧
    (∀ Q ∉ w798904 M E, ∀ τ, w137641 τ →
      τ ∈ closure {τ' | w137641 τ' ∧ aeval (fun s => w317447 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (w935068 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ w798904 M E →
      IsIntegral (w592864 M E)
        (algebraMap (w592864 M E) (FractionRing (w592864 M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (w592864 M E) (FractionRing (w592864 M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | w137641 τ} ∧ ∀ τ, w137641 τ →
        aeval (fun s => w317447 M E s τ) Q * v τ =
          aeval (fun s => w317447 M E s τ) P

def w646845 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (w935068 g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (w935068 g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (w277345 g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, w137641 τ →
      aeval (Sum.elim (fun a => w667951 M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, w137641 τ → ∀ f,
      aeval (Sum.elim (fun a => w667951 M τ a) fun y => value y τ) (W f) =
        c * w593078 M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (w935068 g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def w010518 (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (w935068 g M ⊕ η) ℚ)) (w531198 : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (w531198 f) = w277345 g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, w137641 τ →
      aeval (Sum.elim (fun a => w667951 M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, w137641 τ → ∀ f, value (w531198 f) τ = w593078 M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (w935068 g M ⊕ η) ℚ ⧸ J)

def w364067 : Prop :=
  w785336 → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (w278660 : ε → ℕ), w944295 g M E w278660 →
    w010518 g M

def w118652 : Prop :=
  ∀ g M : ℕ, w010518 g M → w646845 g M

theorem w250148 (h₁ : w364067) (h₂ : w118652)
    (hN : w785336) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (w278660 : ε → ℕ) (hA : w944295 g M E w278660) :
    w646845 g M :=
  h₂ g M (h₁ hN g M ε E w278660 hA)

end w439130.w611278.v276569
