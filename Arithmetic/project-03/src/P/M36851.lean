module
public import P.M43957
public import P.M35908
public import P.M48005
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

def w101956 (M : ℕ) : Subfield ℂ :=
  Subfield.closure {w281611 M 1}

def w256730 (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) :
    MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ →ₐ[ℂ]
      MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def w023407 (φ : ℂ ≃+* ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (fun c => φ (w667951 M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (w304546 M τ z (σ.symm c)) / ε (σ.symm c))

def w904008 (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ w211493 g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ |
      Q ∈ w211493 g M ∧ ∀ m, Q.coeff m ∈ w101956 M}

def w343788 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ,
      (∀ m, P.coeff m ∈ w101956 M) →
      (P ∈ w211493 g M ↔
        w256730 σ (w566588 M k) (P.map (φ : ℂ →+* ℂ)) ∈ w211493 g M)

def w987201 : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ w101956 M → ψ x ∈ w101956 M) ∧
      ∀ (k : ℕ) (c : w935068 g M), w566588 M k c ∈ w101956 M

def w403209 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ w211493 g M, eval (w023407 φ σ (w566588 M k) τ z) P = 0

def w970501 : Prop :=
  w987201 → ∀ (g M : ℕ) (hM : 0 < M), w904008 g M →
    w343788 g M hM → w403209 g M hM

def w545736 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ T : Finset (w935068 g M), w699993 M T → w699993 M (T.map σ.toEmbedding)

def w566916 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, w137641 τ₁ → w137641 τ₂ → w760747 M τ₁ τ₂ →
      ∀ z, ∃ z', w807951 M τ₁ τ₂ z z'

def w280386 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), w137641 τ' ∧
        (fun c => w566588 M k c * w667951 M τ' (σ c)) = κ • (φ ∘ w667951 M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (w304546 M τ z c)) =
            r • fun c => w566588 M k c * w304546 M τ' z' (σ c)

def w503219 : Prop :=
  w031885 → w446931 → w545736 → w343133 →
    w566916 → w518047 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      w403209 g M hM → w280386 g M hM

def w816635 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ), 1 ≤ g → 0 < M → w137641 τ →
    ∀ P : MvPolynomial (w935068 g M) ℂ,
      (∀ z, eval (fun c => ε c * w304546 M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * w304546 M τ z (σ c)) P = 0

def w429076 : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def w091166 : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), w011239 0 M hM

def w101890 : Prop :=
  w816635 → w036464 → w821816 → w738471 →
    w429076 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      w280386 g M hM → w011239 g M hM

def w975776 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → w011239 g M hM

end w439130.w611278
