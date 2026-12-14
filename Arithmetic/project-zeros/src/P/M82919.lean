module

public import P.M58662
public import P.M41277
public import P.M79029
public import P.M84816
public import P.M98670
public import P.M29208
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace w920300

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def w856676 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def w008144 (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ w856676 (L := L) v j, φ x.2) / ((w856676 (L := L) v j).ncard : ℂ)

def w365565 (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  w008144 φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def w258296 (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, w365565 φ s vj

def w682963 {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def w229611 : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def w648734 (h : w229611 K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def w580628 : w229611 K L →* Gal(L/K) where
  toFun := w648734
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def w903081 (ψ : Gal(L/K) →* ℂˣ) : w229611 K L →* ℂˣ :=
  ψ.comp w580628

open scoped Classical in
def w838591 [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : w043154 K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def w049617 (ψ : Gal(L/K) →* ℂˣ) (c : w043154 K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.w340140 ↔ ψ τ ≠ 1)

def w303974 (φ : Gal(L/K) → ℂ) (h : w229611 K L) : ℂ :=
  φ (w648734 h)

def w806548 [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, w150584 (w883580.w761053 L) σ s pj

end

end w920300
