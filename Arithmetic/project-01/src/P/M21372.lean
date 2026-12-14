module
public import P.M60722

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open NumberField IsDedekindDomain Module w681870

def w716735 (K : Type) [Field K] [NumberField K] (A : w864268 K) (m : w219925 K A.v777681 A.dim)
    (H : ℝ) : Prop := w249072 m (w170831 K (𝓞 K) (m.w876779 K A.v777681)) H ∧
  ∀ 𝒩 : w611878 A (𝓞 K), 𝒩.w119823 → w249072 m (𝒩.w036980 (m.w876779 K A.v777681)) H

def w315686 (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K),
    w219925 K A.v777681 A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.w428201 w) →
    ∀ m : w219925 K A.v777681 A.dim, m.v703907 → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def w058013 (C : ℕ → ℕ → ℕ) : Prop := w315686 C fun K _ _ A m E => ∀ H,
  (v133500 K A.v777681 fun L' K' _ _ _ _ _ => w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H) →
    w716735 K A m (H + E)

def w842146 (C : ℕ → ℕ → ℕ) : Prop := w315686 C w716735

end w439130.w611278.v274497
