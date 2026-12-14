import P.M55994

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def w149587 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (w092630 p K x (ρ i))

def w147075 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, w130144 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def w800910 (x : w300491 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : w007973 K (m + 1) (σ ⊕ ν)) : v129527 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (w317477 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def w430635 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, w130144 p K (m + 1) w c (x l)) →
  w575651 p m K w c (w092630 p K x (v882934 ρ)) →
    ∃ g, w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g

def w876615 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : v174850 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ w271546 p _ K 1 k →
  (∀ l, w130144 p K (m + 1) w c (x l)) → w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g →
  w135607 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (w800910 p m x g Q).coeff I ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w716879 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : v174850 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ w271546 p _ K 1 k → w648973 p m ρ t k Q →
  (∀ l, w130144 p K (m + 1) w c (x l)) → w575651 p m K w c (w092630 p K x (v882934 ρ)) →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, w731930 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (w800910 p m x g Q).coeff I ∈
      w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w559869 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : v174850 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ w271546 p _ K 1 k →
  (∀ l, w130144 p K (m + 1) w c (x l) ∧ ∀ a, w130144 p K (m + 1) w c (v l a)) →
  w147075 p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (w149587 p ρ x) g →
  (∀ I' : v174850 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (w800910 p m x g Q).coeff I' ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : v174850 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, w731930 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (w800910 p m x g Q).coeff I' ∈
      w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, w731930 p I a + 3 * p ^ m ≤ t * p ^ m → (w578634 p m x v Q).coeff I ∈
    (𝔅 ⊔ w712334 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (w092630 p K x (ρ i.1)) fun a => ∑ l, w092630 p K x (pderiv l (ρ i.1)) * v l a) *
      w714333 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def w960165 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S),
  k < t → w648973 p m ρ t k Q → IsUnit (w092630 p K x (v882934 ρ)) → Q = 0

def w475466 : Prop := v748001.w800262 → w693050 → w430635
def w650876 : Prop := v748001.w800262 → v697191 → w876615
def w275460 : Prop := v748001.w800262 → v697191 → w716879
def w085168 : Prop := v748001.w800262 → v697191 → w901800 → w559869

end w439130.w078010
