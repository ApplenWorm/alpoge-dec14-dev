module
public import P.M10717

@[expose] public section

namespace w387988.w875162.w445806

open w351061 Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev w314900 (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def w050872 (Λ : PeriodPair) : w314900 p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (w734033 Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (w734033 Λ h a)

def w559459 (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → w314900 p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def w231546 (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (w314900 p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (w559459 ![1, 0] (m 0)) (Q r) * rename (w559459 ![0, 1] (m 1)) (Q (k - r))

def w129967 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : w314900 p → w314900 p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def v563674 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def w868106 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    w734033 Λ ![1, 0] a ∉ Λ.lattice ∧ w734033 Λ ![0, 1] a ∉ Λ.lattice

def w575849 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → w919860 Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (w734033 Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (w734033 Λ ![0, 1] (m 1))

def w655816 : Prop := w868106 → w575849

def w068495 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    w919860 Λ (∑ i, (b i : ℂ) • fun m => w396804 Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (w050872 Λ) (w231546 Q S b a k)

def w271953 : Prop := w868106 → w575849 → w068495

def w877795 : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), v563674 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, v563674 (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, v563674 (P * Q) ≤ v563674 P * v563674 Q) ∧
    (∀ P : MvPolynomial σ ℤ, v563674 (rename f P) ≤ v563674 P) ∧
    (∀ c : ℤ, v563674 (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, v563674 (X i : MvPolynomial σ ℤ) = 1

def w639006 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ v563674 (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (w231546 Q S b a k).totalDegree ≤ T + 3 ∧
        v563674 (w231546 Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def w142678 : Prop := w877795 → w639006

def w831915 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (w129967 g) (w231546 Q S b a k) = w231546 Q S b a k

def w876563 : Prop :=
  ∀ (L : IntermediateField ℚ v864631) (x : v864631), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def w896852 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ v864631) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    w857836 L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : v864631) : ℂ) = aeval (w050872 Λ) (w231546 Q S b a k)

def w762925 : Prop := w876563 → w831915 → w896852

def w299297 : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + v563462 d h p / 10 * (T + 3) ≤ v563462 d h p ^ 2 * T / 10

def w237199 : Prop :=
  w763427 → w252001 → w068495 → w639006 → w896852 →
    w299297 → w375393

end w387988.w875162.w445806
