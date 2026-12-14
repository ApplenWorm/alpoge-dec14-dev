module
public import P.M78240
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace w702762.w129986
open NumberField Module IsDedekindDomain

open Classical in
def w467866 (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def w908950 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def w803152 {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def w546240 : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def w313259 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, w908950 w σ ∧ w467866 K σ ≠ 0

def w672453 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → w908950 w σ →
    (p : ℤ) ^ w467866 K σ ∣ discr K

def w590581 : Prop := ∀ (K : w061165) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def w449737 : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    w803152 m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def w202686 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def w826474 : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ w803152 m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def w899844 : Prop := w546240 → w784930 → w364324
def w935498 : Prop := w364324 → w839030 ∧ w472830
def w018498 : Prop := w313259 → w672453 → w590581
def w917395 : Prop := w590581 → w364324 → w424840
def w021733 : Prop := w449737 → w202686 → w364324 → w826474
def w045889 : Prop := w826474 → w956116

theorem w846923 (core : w784930) (dvd : w546240) (w727026 : w313259) (le : w672453) (root : w449737)
    (roots : w202686) (w595605 : w899844) (multiplicity : w935498) (index : w018498)
    (w527181 : w917395) (classes : w021733) (torsion : w045889) :
    w364324 ∧ w839030 ∧ w472830 ∧ w424840 ∧ w956116 :=
  have h := w595605 dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, w527181 (index w727026 le) h, torsion (classes root roots h)⟩

end w702762.w129986
