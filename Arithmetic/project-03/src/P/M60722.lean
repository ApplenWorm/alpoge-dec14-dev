module
public import P.M13683

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module w681870

def w988404 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K),
    w219925 K A.v777681 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.w428201 w) →
    ∀ m : w219925 K A.v777681 A.dim, m.v703907 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def w306920 (C : ℕ → ℕ → ℕ → ℕ) : Prop := w988404 C fun K _ _ A m H =>
  v133500 K A.v777681 fun L' K' _ _ _ _ _ =>
    w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H

def w865001 (C : ℕ → ℕ → ℕ → ℕ) : Prop := w988404 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : w864268 L') [Algebra A.v777681 A'.v777681],
    w765773 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.v777681 A'.v777681) →
      ∀ 𝒩 : w611878 A' (𝓞 L'), 𝒩.w119823 ∨ IsProper 𝒩.hom →
        w249072 m (𝒩.w036980 (m.w876779 L' A'.v777681)) H

def w105400 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  w988404 C fun K _ _ _ m H => m.w309385 ≤ ((finrank ℚ K * H : ℝ) : EReal)

def w074788 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.w428201 w) ∧
    ∃ m : w219925 K A.v777681 A.dim, m.v703907 ∧ ∀ m' : w219925 K A.v777681 A.dim,
      m'.v703907 ↔ ∃ a : K, m'.w876779 K A.v777681 = algebraMap K A.v777681 a • m.w876779 K A.v777681

end w439130.w611278.Dual
