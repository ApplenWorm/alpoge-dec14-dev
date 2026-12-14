import P.M78240
import Mathlib.RingTheory.DedekindDomain.AdicValuation

section

noncomputable section
namespace w403962.w290609.v555161
open w702762 NumberField Module IsDedekindDomain

open Classical in
def w467866 (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def w908950 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def w803152 {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z =
      w.valuation K y ^ l

def w546240 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def w313259 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, w908950 w σ ∧ w467866 K σ ≠ 0

def w672453 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    w908950 w σ → (p : ℤ) ^ w467866 K σ ∣ discr K

def w590581 : Prop := ∀ (K : w061165) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def w449737 : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z →
    IntermediateField.adjoin K {θ} = ⊤ → w803152 m l z → p.Prime → (p : ℤ) ∣ discr M →
        p ∣ l * m ∨ (p : ℤ) ∣ discr K

def w202686 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M]
    [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def w018498 : Prop := w313259 → w672453 → w590581

end w403962.w290609.v555161
