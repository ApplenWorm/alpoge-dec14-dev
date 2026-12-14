import Mathlib
import P.M62824
import P.M45796
import P.M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E

open MvPolynomial w733392.G

noncomputable section

def v746011 {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def w534134 {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def w515026 (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def w009923 (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def w687699 (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def v821188 (δ : ℕ) : ℕ := δ ^ 20000

def w543874 (δ : ℕ) : ℕ := δ ^ 28

def w513320 (δ : ℕ) : ℕ := δ ^ 27

def w957363 (δ : ℕ) : ℕ := 11 ^ 10 * w687699 δ

def w796539 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ v746011 j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def w813283 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  w796539 j m ∧ 0 < m.totalDegree

def w381272 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def w028712 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def w178212 {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def w279396 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → w813283 j (m j) ∧ (m j).totalDegree ≤ δ ∧ w061632 (m j) ≤ 2 ^ (δ ^ 2)

def w568816 (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ w061632 (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ w061632 (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def w960950 {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ w568816 δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ w279396 z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def w597018 {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ w515026 z → w632472 G (v821188 δ) → aeval ξ G ≠ 0

section w895891

variable {w871030 : Type*} [Field w871030] [CharZero w871030]

def w608704 (z : ℕ) (η : Fin 10 → w871030) : Subalgebra ℚ w871030 := Algebra.adjoin ℚ (η '' w009923 z)

def w215002 (z : ℕ) (η : Fin 10 → w871030) : IntermediateField ℚ w871030 :=
  IntermediateField.adjoin ℚ (η '' w009923 z)

def w943568 (z : ℕ) (η : Fin 10 → w871030) : IntermediateField ℚ w871030 :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def w140923 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) : Fin 5 → w871030 :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def w656543 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) : Fin 5 → w871030 :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def w312948 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) : w871030 :=
  w656543 lam η 0 - w140923 lam η 0

def w802876 {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (w608704 z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (w215002 z η) w871030 ∧ Module.finrank (w215002 z η) w871030 ≤ w687699 δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def w101243 (z : ℕ) (η : Fin 10 → w871030) (d : Derivation ℚ w871030 w871030) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def v774328 (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ w534134 z, pderiv j (m j)

def w916375 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) : w871030 :=
  aeval η (v774328 z m) * aeval (w140923 lam η) (v601280 ℤ) * aeval (w656543 lam η) (v601280 ℤ)

def w196953 (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (k : ℕ) : Set w871030 :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / w916375 z lam m η ^ k}

end w895891

def w171756 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def w827330 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def w022117 (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * w827330 i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ w171756 ((D ℤ)^[j] (X i)) * (w827330 0 - w171756 0) ^ j

def w138863 : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ v746011 j →
    ∀ (L : Type) [Field L] [CharZero L] (w702372 : L) (l1 : Fin n → L),
      (w702372 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          w702372 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          w796539 j (bind₁ (w381272 j c) G)

def w316281 : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (w381272 j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (w028712 j c) H).totalDegree = H.totalDegree ∧
    w061632 (bind₁ (w381272 j c) H) ≤ w061632 H * (b + 1) ^ H.totalDegree ∧
    w061632 (bind₁ (w028712 j c) H) ≤ w061632 H * (b + 1) ^ H.totalDegree ∧
    bind₁ (w381272 j c) (bind₁ (w028712 j c) H) = H ∧
    bind₁ (w028712 j c) (bind₁ (w381272 j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (w796539 j' H → w796539 j' (bind₁ (w381272 j c) H)) ∧
        pderiv j' (bind₁ (w381272 j c) H) = bind₁ (w381272 j c) (pderiv j' H)

def v297605 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        w960950 x z δ ξ lam mu m ∧ w597018 z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → w061632 (m j) ≤ 2 ^ δ) ∧
          ∀ i, w061632 (lam i) ≤ 2 ^ δ ∧ w061632 (mu i) ≤ 2 ^ δ

def w867256 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → w960950 x z δ ξ lam mu m →
      ∃ (w871030 : Type) (_ : Field w871030) (_ : CharZero w871030) (η : Fin 10 → w871030), w802876 z δ ξ m η

def w284202 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → w802876 z δ ξ m η →
      w802876 z δ (fun i => aeval ξ (w028712 j c i)) (fun i => bind₁ (w381272 j c) (m i))
        (fun i => aeval η (w028712 j c i))

def w711892 : Prop :=
  ∀ (n z0 T' ω w109557 : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → w813283 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ w109557) →
    T' * (∏ j ∈ w534134 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (w109557 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ w109557 + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ w534134 (n := n) z0, A j * Rel j).coeff i = 0

def w298552 : Prop :=
  ∀ (n z0 T' ω w109557 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → w813283 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ w109557) →
    (∀ ι, w061632 (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, w061632 ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ w534134 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (w109557 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let w373012 := Fintype.card I + n * T' * (w109557 + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (w373012 * (2 * h + w373012))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ w109557 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (w373012 * (2 * h + w373012))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ w534134 (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def w802810 (z δ γ : ℕ) : ℕ := (w957363 δ * γ + 1) ^ z * (w957363 δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def w198710 (z δ γ β : ℕ) : ℕ := 2 ^ (w802810 z δ γ * (2 * (β * w957363 δ) + w802810 z δ γ))

def w008758 : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → w279396 z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → w061632 u ≤ 2 ^ β → w061632 v ≤ 2 ^ β →
      ∃ b : Fin (w957363 δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ w515026 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (w198710 z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (w957363 δ + 1), b i * u ^ (w957363 δ - i.val) * v ^ i.val = ∑ j ∈ w534134 z, A j * m j

def w873100 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → w279396 z δ m → w802876 z δ ξ m η →
    v.totalDegree ≤ γ → w061632 v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (w957363 δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ w515026 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (w198710 z δ γ β : ℤ)) ∧
        ∑ i : Fin (w957363 δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def w383368 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → w279396 z δ m → w802876 z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030), w932045 (κ := w943568 z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def w086735 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), w932045 (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def w481180 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), w767388 y → w767388 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → w960950 (w178212 y q) z δ ξ lam mu m → w597018 z δ ξ →
    ∀ (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030), w802876 z δ ξ m η →
      aeval (w140923 lam η) (w575353 ℤ) = 0 ∧ aeval (w656543 lam η) (w575353 ℤ) = 0 ∧ w312948 lam η ≠ 0 ∧
        aeval (w140923 lam η) (v601280 ℤ) ≠ 0 ∧ aeval (w656543 lam η) (v601280 ℤ) ≠ 0 ∧ aeval η (v774328 z m) ≠ 0

def w885529 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030),
    w802876 z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ w871030 w871030, w101243 z η d i

def w859153 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (d : Derivation ℚ w871030 w871030) (i : Fin 10),
    1 ≤ δ → w279396 z δ m → w802876 z δ ξ m η → aeval η (v774328 z m) ≠ 0 → i.val < z → w101243 z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (v774328 z m) * d (η j) = aeval η G

def w854122 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030),
    1 ≤ δ → w568816 δ lam mu → w279396 z δ m → w802876 z δ ξ m η → w916375 z lam m η ≠ 0 →
      (∀ k, (0 : w871030) ∈ w196953 z δ lam m η k ∧
        ∀ φ ψ, φ ∈ w196953 z δ lam m η k → ψ ∈ w196953 z δ lam m η k →
          φ + ψ ∈ w196953 z δ lam m η k ∧ -φ ∈ w196953 z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ w196953 z δ lam m η k → ψ ∈ w196953 z δ lam m η k' → φ * ψ ∈ w196953 z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → w196953 z δ lam m η k ⊆ w196953 z δ lam m η k') ∧
      (∀ (d : Derivation ℚ w871030 w871030) (i : Fin 10), i.val < z → w101243 z η d i →
        ∀ k φ, φ ∈ w196953 z δ lam m η k → d φ ∈ w196953 z δ lam m η (k + 2))

def w029105 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → w568816 δ lam mu → w279396 z δ m → w802876 z δ ξ m η →
    w916375 z lam m η ≠ 0 →
    ∀ (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030), w932045 (κ := w943568 z η) (η w) nu π →
      ∀ φ ∈ w196953 z δ lam m η 20, φ ≠ 0 →
        ((-(w513320 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((w513320 δ : ℕ) : ℤ) : WithTop ℤ)

def w708062 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (w871030 : Type) [Field w871030] [CharZero w871030]
    (η : Fin 10 → w871030) (d : Fin 10 → Derivation ℚ w871030 w871030),
    1024 ≤ δ → w960950 (w178212 y q) z δ ξ lam mu m → w802876 z δ ξ m η →
    (∀ i : Fin 10, i.val < z → w101243 z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (w140923 lam η 0) = 0) →
      v818239 (y 0) ≤ (v821188 δ : ℝ)

end

end w733392.E
