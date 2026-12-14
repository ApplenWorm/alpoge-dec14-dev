import P.M55994

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def w700826 {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def w811749 (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    w300491 p ι (v129527 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    w700826 p ((δ : WittVector p _) * WittVector.map C u₁ *
      w317477 p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + w317477 p (fun _ : Option ι => m + 1) S (some l))

def w504028 {K : Type} [Field K] [Algebra K S] (Q : w007973 K (m + 1) ι) (x : w300491 p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : v129527 S fun _ : Option ι => m + 1 :=
  ev K _ (w811749 p m x u₁ e δ n) Q

def w705243 {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x u' t : w300491 p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ w271546 p _ K 1 k ∧
    w529072 p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ w575651 p m K w c u ∧
    (∀ l, w575651 p m K w c (x l)) ∧ ∀ i, w130144 p K (m + 1) w c (y i)
end Defs

def w966617 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x u' t : w300491 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (v174850 fun _ : Option ι => m + 1) → (v174850 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (w578634 p m x v Q).coeff I =
      ∑ J ∈ (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      w714333 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def w331467 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x u' t : w300491 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → w135607 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def w596013 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : w007973 K (m + 1) ι) (e : ι → ℤ) (x u' t : w300491 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * w714333 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def w145112 : Prop := v748001.w800262 → v697191 → w901800 → w966617
def w894257 : Prop := v748001.w800262 → v697191 → w331467
def w598534 : Prop := v748001.w800262 → v697191 → w596013

end w439130.w078010
