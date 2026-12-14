module
public import P.M33885
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

abbrev w043739 (g M : ℕ) : Type :=
  (w935068 g M ⊕ w935068 g M) ⊕ (w935068 g M × Fin g)

def w645936 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => w304546 M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def w170417 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w043739 g M → ℂ :=
  Sum.elim (w200916 M τ z) fun p => w645936 M τ z p.1 p.2

def w709934 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ) (z : Fin g → ℂ) :
    w043739 g M → ℂ :=
  Sum.elim (w039096 M τ σ ε z) fun p => ε p.1 * w645936 M τ z (σ p.1) p.2

def w516542 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ Q : MvPolynomial (w043739 g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z, eval (w170417 M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ' → ∀ z : Fin g → ℂ,
        eval (w709934 M τ' σ (w566588 M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def w051564 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), w516542 g M hM → w818856 g M hM

def w646209 : w043739 g M → w935068 g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def w986586 : w043739 g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev w054800 (m : w043739 g M →₀ ℕ) : Type :=
  Σ x : w043739 g M, Fin (m x)

def w445027 {m : w043739 g M →₀ ℕ} (n : w054800 m → Fin g → ℤ) (s : w054800 m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((w646209 s.1).1 j : ℕ) : ℚ) / M

def w694571 {m : w043739 g M →₀ ℕ} (n : w054800 m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => w445027 n s j * w445027 n s k

def w500513 {m : w043739 g M →₀ ℕ} (n : w054800 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if w986586 s.1 then w445027 n s else 0

def w989072 {m : w043739 g M →₀ ℕ} (n : w054800 m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : w935068 g M × Fin g => w445027 n s p.2) s.1

def w905437 {m : w043739 g M →₀ ℕ} (n : w054800 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, w445027 n s j * (((w646209 s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def w724644 (m : w043739 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : w054800 m → Fin g → ℤ // w694571 n = A ∧ w500513 n = v},
    (w989072 n.1 : ℂ) * w905437 n.1

def w800728 (Q : MvPolynomial (w043739 g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * w724644 m A v

def w302764 (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (w043739 g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), w137641 τ →
    Summable (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖w800728 Q w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z‖) ∧
      HasSum (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          w800728 Q w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z)
        (eval (w170417 M τ z) Q)

def w807343 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : w043739 g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    w724644 m A v ∈ w101956 M ∧
      (w724644 m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def w342372 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ (Q : MvPolynomial (w043739 g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), w137641 τ' →
      HasSum (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (w800728 Q w294945.1 w294945.2) * w329949 w294945.1 w294945.2 τ' z)
        (eval (w709934 M τ' σ (w566588 M k) z) (Q.map (φ : ℂ →+* ℂ)))

def w566927 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), w302764 g M → w807343 g M →
    w574196 g → w342372 g M hM → w516542 g M hM

end w439130.w611278
