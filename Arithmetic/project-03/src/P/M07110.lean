import P.M93063

noncomputable section
namespace w439130.v810589
open NumberField Module

open Classical in
def w545168 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F],
  (∀ (v : InfinitePlace E) (x : F), v (Algebra.norm E x) ^ v.mult =
    ∏ w ∈ Finset.univ.filter fun w : InfinitePlace F => w.comap (algebraMap E F) = v, w x ^ w.mult) ∧
  ∃ below : FinitePlace F → FinitePlace E,
    (∀ w, (below w).maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.comap (algebraMap (𝓞 E) (𝓞 F))) ∧
    ∀ v, ∃ S : Finset (FinitePlace F), (∀ w, w ∈ S ↔ below w = v) ∧ ∀ x : F, v (Algebra.norm E x) = ∏ w ∈ S, w x

def w272841 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ (A : Subring K) (A' : Subring L) (hθ : θ ∈ A')
    (hA : ∀ y : A, algebraMap K L y ∈ A'), (∀ y ∈ G, y ∈ A) → ∀ w ∈ H, ∃ (hw : w ∈ A') (q : Polynomial A),
      q.map A.subtype = (Algebra.lmul K L w).charpoly ∧ ∀ (S : Type) [CommRing S] [IsDomain S] (χ : A →+* S)
        (χ' : Fin (finrank K L) → A' →+* S), (∀ s y, χ' s ⟨_, hA y⟩ = χ y) → (Function.Injective fun s => χ' s ⟨θ, hθ⟩) →
        q.map χ = ∏ s, (Polynomial.X - Polynomial.C (χ' s ⟨w, hw⟩))

def w254587 : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F],
  (Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 F)) : ℤ) ≤ |discr F| ∧ ∀ (𝔭 : Ideal (𝓞 E)) (θ : 𝓞 F), 𝔭.IsMaximal →
    (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤ → ∃ c ∉ 𝔭,
      (∀ x : 𝓞 F, c • x ∈ Algebra.adjoin (𝓞 E) {θ}) ∧ ∀ δ ∈ differentIdeal (𝓞 E) (𝓞 F),
        Polynomial.aeval θ (Polynomial.derivative (minpoly (𝓞 E) θ)) ∣ c • δ

end w439130.v810589
