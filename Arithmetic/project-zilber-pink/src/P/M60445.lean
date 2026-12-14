module
public import P.M13323

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial Complex

variable {g : ℕ}

def w352600 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : w935068 g N → ℂ :=
  fun c => w304546 N τ z c

def w778996 (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def w030968 (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • w778996 τ p q

def w807951 (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ w352600 N τ' z' = κ • w352600 N τ z

def w244907 (M N : ℕ) (c c' : w935068 g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def w940065 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : w935068 g N), τ.IsSymm →
    w304546 N τ (z + w778996 τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        w304546 N τ z c

def w906586 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → w760747 M τ τ' →
      w807951 N τ τ' (w030968 τ M p q) (w030968 τ' M p q)

def w343133 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → w137641 τ →
    w352600 N τ z ≠ 0

def w533293 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → w137641 τ →
    w807951 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • w778996 τ p q

def w552135 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → w137641 τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (w352600 N τ z) fun j c =>
        fderiv ℂ (fun w => w304546 N τ w c) z (Pi.single j 1)

def w252866 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → w137641 τ →
    w352600 N τ z ≠ 0

def w397741 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → w137641 τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (w352600 N τ z) fun j c =>
        fderiv ℂ (fun w => w304546 N τ w c) z (Pi.single j 1)

def w903409 : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (w935068 g N) ℂ), w137641 τ →
      G.IsHomogeneous k → (∀ p q, eval (w352600 N τ (w030968 τ m p q)) G = 0) →
        ∀ z, eval (w352600 N τ z) G = 0

def w859521 : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (w935068 g N) ℂ), w137641 τ →
      G.IsHomogeneous k → (∀ p q, eval (w352600 N τ (w030968 τ m p q)) G = 0) →
        ∀ z, eval (w352600 N τ z) G = 0

def w981772 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ y : w935068 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (w935068 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (w352600 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • w352600 N τ z

def w533939 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w137641 τ' →
      (∀ p q, w807951 N τ τ' (w030968 τ M p q) (w030968 τ' M p q)) →
        ∀ z, ∃ z', w807951 N τ τ' z z'

def w283092 : Prop :=
  w859521 → w343133 → w981772 → w533939

def w262013 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → w137641 τ → w137641 τ' →
    (∀ z, ∃ z', w807951 N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, w807951 N τ τ' z (F z)

def w510888 : Prop :=
  w533293 → w552135 → w343133 → w262013

def w637888 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    w137641 τ → w137641 τ' → Continuous F → (∀ z, w807951 N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • w778996 τ p q) = F z + μ

def w620731 : Prop :=
  w940065 → w533293 → w637888

def w861045 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → w137641 τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • w778996 τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def w364802 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → w137641 τ → w137641 τ' →
    (∀ z, w807951 N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ w030968 τ M p q + b = w030968 τ' M p q + (N : ℂ) • w778996 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      w823174 (M * N) γ ∧ τ' = w004090 γ τ

def w805969 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 (M * N) γ → ∃ ε : w935068 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', w244907 M N c c' → ε c = ε c') ∧
        ∀ τ, w137641 τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, w667951 M (w004090 γ τ) c = κ * ε c * w667951 M τ c

def w712227 : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M), 2 ≤ N → 0 < M →
    N ∣ M → w137641 τ → ∃ c', w244907 M N c c' ∧ w667951 M τ c' ≠ 0

def w752954 : Prop :=
  w343133 → w712227

end w439130.w611278
