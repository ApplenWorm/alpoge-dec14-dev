module
public import P.M40686
public import P.M37195
public import P.M54094

@[expose] public section

namespace w439130.w642147.w451509

open MvPolynomial

def w442725 (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => w442725 Q j + Q (w442725 Q j) * (Q (w442725 Q j) + 1)

def w075984 (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def w892680 (m r : ℕ) : ℕ := w075984 m r * r

def w386924 (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def w614940 (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (w386924 k n s e J) + e

def v071705 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := w553742 N k K + 1
  let J := w988347 N k
  let Q := fun s => G (w386924 k m s e J)
  B e (w095311 N k e K (∑ j ∈ Finset.range (k + 1), w614940 G k m (w442725 Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), w892680 (k + 1 + m) (Q (w442725 Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module w439130.w642147 w439130.V.w618655

def w067136 : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, v992012 (w442725 Q j) (E b)) ∧ w991101 T E ρ ∧
        ∀ H : MvPolynomial T ℤ, v992012 (Q (w442725 Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def w930078 : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, v992012 r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, w892680 (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, v992012 r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def w260307 (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    w065634 ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, v992012 s (E b)) → w991101 T E ρ → ∀ x : Fin n → L, (∀ i, w941099 ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ v992012 (G (w386924 k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, w937487 ρ (x i) ≤ w341241 (w544684 ρ ∪ ⋃ i, w600003 ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + w127683 ρ) + log |(discr L : ℝ)| +
          w614940 G k n s e J

def w801096 : Prop := ∀ G : ℕ → ℕ, w439130.V.w214750.w291154 G G → w260307 G

def w495236 : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), w260307 G → w067136 → w930078 → w046136 →
    w439130.w165611.w451509.w628722 B → w430944 (v071705 G B)

end

end w439130.w642147.w451509
