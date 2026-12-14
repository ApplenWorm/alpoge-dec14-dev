module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

abbrev w636089 (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) : Type :=
  Σ x : w935068 g M ⊕ w935068 g M, Fin (m x)

def w617845 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (s : w636089 m) : w935068 g M :=
  Sum.elim id id s.1

def w870620 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) (s : w636089 m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((w617845 s).1 j : ℕ) : ℚ) / M

def w616436 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => w870620 n s j * w870620 n s k

def w940007 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then w870620 n s else 0

def w397868 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, w870620 n s j * (((w617845 s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def w992656 (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : w636089 m → Fin g → ℤ // w616436 n = A ∧ w940007 n = v},
    w397868 n.1

def w855833 (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * w992656 m A v

def w329949 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def w644496 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (w667951 M τ) fun c => w304546 M τ z c

def w862460 (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def w698547 (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def w508611 (d e : ℕ) (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => w862460 m = d ∧ w698547 m = e),
    monomial m (P.coeff m)

def w866161 (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ,
    P ∈ w211493 g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      w137641 τ → eval (w644496 M τ z) (w508611 d e P) = 0

def w933141 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : w636089 m → Fin g → ℤ | w616436 n = A}

def w308816 (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), w137641 τ →
    Summable (fun n : w636089 m → Fin g → ℤ =>
        ‖w397868 n * w329949 (w616436 n) (w940007 n) τ z‖) ∧
      HasSum (fun n : w636089 m → Fin g → ℤ =>
          w397868 n * w329949 (w616436 n) (w940007 n) τ z)
        (eval (w644496 M τ z) (monomial m 1))

def w840056 (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), w137641 τ →
    Summable (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖w855833 P w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z‖) ∧
      HasSum (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          w855833 P w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z)
        (eval (w644496 M τ z) P)

def w411929 : Prop :=
  ∀ g M : ℕ, w933141 g M → w308816 g M → w840056 g M

def w744976 : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def w574196 (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ w294945, c w294945 ≠ 0 → w294945.1.IsSymm ∧ (∀ j k, ((D : ℚ) * w294945.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * w294945.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), w137641 τ →
      Summable (fun w294945 => ‖c w294945 * w329949 w294945.1 w294945.2 τ z‖) ∧
        HasSum (fun w294945 => c w294945 * w329949 w294945.1 w294945.2 τ z) 0) →
    c = 0

def w549395 : Prop :=
  w744976 → ∀ g : ℕ, w574196 g

def w175462 : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def w804849 (g M : ℕ) : Prop :=
  w933141 g M → 0 < M →
    ∀ (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), w992656 m A v ∈ w101956 M ∧
      (w992656 m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def w350998 (g M : ℕ) (hM : 0 < M) : Prop :=
  w933141 g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (w992656 m A v) =
        (∏ x ∈ m.support, Sum.elim (w566588 M k) (w566588 M k) x ^ m x) *
          w992656 (m.mapDomain (Sum.map σ σ)) A v

def w437369 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (w281611 M 1) = w281611 M k →
    ∀ σ : w935068 g M ≃ w935068 g M, (∀ c, σ c = w935257 hM k c) →
    ∀ (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      w855833 (w256730 σ (w566588 M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (w855833 P A v)

def w562561 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), w933141 g M → w350998 g M hM →
    w437369 g M hM

def w710161 (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (d e : ℕ),
    w508611 d e (w256730 σ ε (P.map (φ : ℂ →+* ℂ))) =
      w256730 σ ε ((w508611 d e P).map (φ : ℂ →+* ℂ))

def w358371 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), w866161 g M → w933141 g M →
    w840056 g M → w574196 g → w804849 g M →
    w437369 g M hM → w710161 g M → w343788 g M hM

def w917423 : Prop :=
  ∀ g M : ℕ, w866161 g M → w933141 g M →
    w840056 g M → w574196 g → w804849 g M →
    w175462 → w904008 g M

end w439130.w611278
