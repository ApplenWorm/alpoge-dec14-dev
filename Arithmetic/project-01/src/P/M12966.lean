import P.M14404

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

def w196196 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → v524605 𝒪 𝓡 𝓕 len

def w597423 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι]
  (P : w007973 K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, w731930 p b l ≤ d * p ^ m) → P ∈ w271546 p _ K 1 d

def w239954 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (I : v174850 fun _ : ι => m + 1), v957260 p 1 I = (∑ l, w731930 p I l : ℕ) / (p : ℝ) ^ m

def w879969 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : w007973 K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → w529072 p m K Q D k e ε N →
    w529072 p m K Q D k' e ε N

def w903564 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : w300491 p ι S) (ν : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (Q : w007973 K (m + 1) ι) (I : v174850 fun _ : κ => m + 1), Q ∈ w271546 p _ K 1 d → (∀ l, w130144 p K (m + 1) w c (x l)) →
  (∀ l k, w130144 p K (m + 1) w c (ν l k)) → (w578634 p m x ν Q).coeff I ∈ w714333 p K (m + 1) w (c * d : ℕ)

def w768940 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S] [Algebra K S]
  (n k k' : ℕ) (r : w300491 p κ S) (e : κ' → κ), k ≤ k' → w712334 p K n k (r ∘ e) ≤ w712334 p K n k' r


structure w308973.w618325 {s r : ℕ} {φ : Type} (P : w308973 s r φ) (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
    (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  w849280 : P.w626514 W T θ g
  degree_lt : D + 1 ≤ T
  w623496 : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  w147500 : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  w113122 : w712000 p m K ρ D W θ Q
  w314307 : w648973 p m ρ θ g Q
  w287860 : w147029 p m B (T - 1) Q
  w117456 : P.w077896 z D W T e t
  units : P.v502187 z (w575651 p m K w g)
  w316947 : w575651 p m K w g (w092630 p K z.x (v882934 ρ))
  elements : P.v960255 z (w130144 p K (m + 1) w g)

namespace w308973
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : w308973 s r φ) (z : v295377 s r φ R)
def w046266 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.v761929 z j l k
def w667821 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse (z.u (P.shape f).real))
def w405588 (p m T j : ℕ) (I : v174850 fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ w731930 p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, w731930 p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * w731930 p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end w308973

def w174628 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : w308973 s r φ) (z : v295377 s r φ (WittVector p S)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.w405588 p m T j I ∧ (w578634 p m z.x (P.w046266 z j) Q).coeff I = c}

def w573508 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : v295377 s r φ (WittVector p S)) :
    Submodule K S :=
  w712334 p K (m + 1) k (v064536 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def w444973 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def w096844 (m D n : ℕ) : ℕ := w444973 m D n * ((n - 1) * (D + 1) + 1)


def w451008 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (I : v174850 fun _ : Fin (s + r) => m + 1),
  P.w618325 p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  w135607 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, w731930 p I i + P.y s * p ^ m < r * T * p ^ m →
  (w578634 p m z.x (P.w046266 z s) Q).coeff I ∈
    (𝔅 ⊔ w573508 p m k ρ z) * w714333 p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def w045354 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : v174850 fun _ : Fin (s + r) => m + 1),
  P.w618325 p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  w135607 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).v798554 D W * p ^ m) * (w578634 p m z.x (P.w667821 z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      w714333 p K (m + 1) (P.v493246 z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * w714333 p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def w050145 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ),
  P.w618325 p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  w135607 p m Γ θ' z.x Q 𝔅 → (∀ I : v174850 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, w731930 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (w578634 p m z.x (P.w046266 z j) Q).coeff I ∈ 𝔅) →
  ∀ I : v174850 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, w731930 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (w578634 p m z.x (P.w667821 z j f) Q).coeff I ∈ 𝔅 * w714333 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def w209125 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : v174850 fun _ : Fin (s + r) => m + 1),
  P.w618325 p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  w135607 p m Γ θ' z.x Q 𝔅 → (∀ I' : v174850 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, w731930 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (w578634 p m z.x (P.w046266 z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, w731930 p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * w731930 p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (w578634 p m z.x (P.w046266 z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      w714333 p K (m + 1) (P.v493246 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * w714333 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)


def w886601 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)), P.w618325 p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.w046266 z j = 1 ∧ P.w046266 z j * M = 1 ∧
    ∀ i l, w130144 p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def w685105 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ), P.w618325 p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  w174628 p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : v174850 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, w731930 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (w578634 p m z.x (P.w046266 z j) Q).coeff I ∈ 𝔅 * w714333 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def w010758 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.w618325 p m D W T θ B e t g K S η ρ Q z w →
  Γ = w444973 m D (s + r) → θ' ≤ w096844 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  w174628 p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  w135607 p m Γ (θ' + 1) z.x Q (𝔅 * w714333 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def w551233 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1)) (f : φ), P.w618325 p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → w135607 p m Γ θ' z.x Q (𝔄 * w714333 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → w174628 p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  w174628 p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      w714333 p K (m + 1) (P.v493246 z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ w573508 p m k ρ z) * w714333 p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) : Submodule K S) : Set S)

def w644643 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : w308973 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : w007973 K (m + 1) (Fin s ⊕ Fin r))
  (z : v295377 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.w618325 p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → w135607 p m (w444973 m D (s + r)) (w096844 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      w714333 p K (m + 1) (P.v493246 z none f) k ⊔ 𝔅 * w714333 p K (m + 1) w k) ∧
    ∃ y ∈ w714333 p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def w229084 : Prop := v748001.w800262 → w807129 → w520516 → w597423 → w768940 → w451008
def w788373 : Prop := v748001.w800262 → w442952 → w879969 → w597423 → w045354
def w024490 : Prop := v748001.w800262 → w901800 → w137077 → w050145
def w841490 : Prop := v748001.w800262 → w901800 → v636811 → w994923 → w597423 →
  w045354 → w050145 → w209125
def w316414 : Prop := v748001.w800262 → w886601
def w938478 : Prop := v748001.w800262 → w901800 → w137077 → w886601 → w685105
def w145178 : Prop := v748001.w800262 → w901800 → w867281 → w597423 → w886601 → w010758
def w676377 : Prop := v748001.w800262 → v636811 → w597423 → w451008 → w209125 → w685105 →
  w551233
def w356390 : Prop := v748001.w800262 → w239954 → ∀ G, w545467 G → w644643 G
def w412773 : Prop := w196196 → v748001.w800262 → w597423 → w903564 → w768940 →
  w239954 → w551233 → w010758 → ∀ G, w644643 G → w892627 G

end w439130.w078010
