import P.M80119

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def w356242 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : w300491 p (σ ⊕ ν) (v129527 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * w317477 p (fun _ : κ => m + 1) S a

def w161160 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : w300491 p (σ ⊕ ν) (v129527 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (w356242 p m v) (w149587 p ρ x l)

def w978851 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : w300491 p (ν × A) S :=
  fun i => ∑ l, w092630 p K x (pderiv l (ρ i.1)) * v l i.2

def w538327 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (w978851 p ρ x v A)).toLinearMap
    (w360719 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      w271546 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def w284011 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : w007973 K (m + 1) (σ ⊕ ν))
  (x : w300491 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : v174850 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ w271546 p _ K 1 k →
  (∀ l, w130144 p K (m + 1) w c (x l)) →
  w147075 p m K w ((c + k + 2) ^ 4) T (w149587 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (w800910 p m x g Q).coeff I' ∈ w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w508449 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : w007973 K (m + 1) (σ ⊕ ν)) (x : w300491 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : v174850 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ w271546 p _ K 1 k → w147075 p m K w d ((θ + k + 1) * p ^ m) (w149587 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (w578634 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v)
        (w800910 p m x g Q)).coeff I

def w157119 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : w300491 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : v174850 fun _ : σ ⊕ ν => m + 1) (I : v174850 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, w130144 p K (m + 1) w c (x l) ∧ ∀ a, w130144 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, w731930 p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, w731930 p I a + U ∧ U ≤ ∑ a ∈ A, w731930 p I a),
        w538327 p m ρ x v A U * w714333 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def w063572 : Prop := v748001.w800262 → v697191 → w284011
def w636311 : Prop := v748001.w800262 → v697191 → w508449
def w240619 : Prop := v748001.w800262 → v697191 → w157119
def w214532 : Prop :=
  v748001.w800262 → w284011 → w508449 → w157119 →
    w559869

end w439130.w078010
