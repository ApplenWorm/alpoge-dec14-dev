import Mathlib

noncomputable section
namespace w439130.w611278.w732448
open Function

abbrev v251379 (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def v910903 (k : Type) [Field k] : v251379 k := algebraMap (RatFunc k) (v251379 k) RatFunc.X

variable {k : Type} [Field k]

abbrev v942309 (u : v251379 k) : Subalgebra (Algebra.adjoin k {u}) (v251379 k) :=
  integralClosure (Algebra.adjoin k {u}) (v251379 k)

def w386139 (s : Set (v251379 k)) : Subgroup (v251379 k ≃ₐ[k] v251379 k) :=
  fixingSubgroup _ (insert (v910903 k) s ∪ {x | IsAlgebraic k x})

def v154270 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def v619793 {s : Set (v251379 k)} {M : Type} [Group M] (χ : w386139 s →* M) : Prop :=
  (∃ s' : Set (v251379 k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (v251379 k)), (∀ c, algebraMap k _ c ∈ O) → v154270 O σ.1 id → χ σ = 1

def w187248 : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def w257916 : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def w012319 : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def v935882 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def w038113 : Prop := ∀ (k : Type) [Field k] (u : v251379 k) (P : Ideal (v942309 u)),
  u = v910903 k ∨ u = (v910903 k)⁻¹ → P.IsMaximal → (∀ x : v942309 u, ∃ c : v942309 u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (v251379 k), (∀ x, x ∈ O ↔ ∃ a b : v942309 u, b ∉ P ∧ x * b = a) ∧
      ∀ x : v942309 u, x.1 ∈ O.nonunits ↔ x ∈ P

def v745445 : Prop := ∀ (k : Type) [Field k] (y : v251379 k), y ∈ v942309 (v910903 k) → y ∈ v942309 (v910903 k)⁻¹ →
  IsAlgebraic k y

def w675371 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (v251379 k))
  (χ : w386139 s →* Multiplicative (ZMod p)) (u : v251379 k), u = v910903 k ∨ u = (v910903 k)⁻¹ → v619793 χ →
    ∃ y ∈ v942309 u, ∀ σ : w386139 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def v766692 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (v251379 k)), s.Finite →
  ∃ v : Finset (v251379 k), ∀ y ∈ v942309 (v910903 k), ∀ y' ∈ v942309 (v910903 k)⁻¹,
    (∀ σ ∈ w386139 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ v942309 (v910903 k), ∃ a' ∈ v942309 (v910903 k)⁻¹,
      (∀ σ ∈ w386139 s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (v251379 k)) (v : Set (v251379 k))

def w625081 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (v251379 k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : w386139 s →* M), (∀ σ, χ σ ^ p = 1) → v619793 χ →
    (Set.range χ).encard ≤ r

def w733608 : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (v251379 k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → v251379 k) (O : Fin N → ValuationSubring (v251379 k))
    (φ : Fin N → v251379 k ≃ₐ[k] v251379 k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ v942309 (v910903 k), y ∈ O i) ∧ v910903 k - a i ∈ (O i).nonunits ∧ (∀ x ∈ insert (v910903 k) s, φ i x = x) ∧
        v154270 (O i) (φ i) (· ^ Fintype.card k ^ m)

def w176232 : Prop := v935882 → w038113 → w675371
def w894963 : Prop := v745445 → w675371 → v766692 → w625081
def w165298 : Prop := v935882 → w038113 → w733608

end w439130.w611278.w732448
