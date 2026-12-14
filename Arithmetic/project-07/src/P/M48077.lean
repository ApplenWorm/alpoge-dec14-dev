module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V.v801307 NumberField Module w351061
open w439130.v896959 (w168457 w627752)

def w107999 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def w587797 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def w253275 : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def w057571 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      v023688 (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def w721846 : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def w293957 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * w627752 F

def w539435 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), w627752 F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ w168457 n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * w627752 F

def w264529 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → w627752 F ≤ H → w168457 L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ w168457 U ≤ K * H ∧ w168457 M ≤ K * w627752 F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      v023688 (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        v023688 (Algebra.norm ℤ U) + K * w627752 F

def w952416 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → w627752 F ≤ H → w168457 L₀ ≤ H →
    (∀ f, w168457 (L f) ≤ H) → w168457 x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, w168457 (g f) ≤ K * H) ∧ w168457 μ ≤ K * H

def w883295 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), w627752 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ w168457 (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ w168457 (w f i) ≤ ν) ∧
      (∀ f, w168457 (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * w627752 F

def w992108 : Prop := w452771 → w721846
def w816804 : Prop := w041269 → w721846 → w293957
def w465182 : Prop := w291650 → w041269 → w721846 → w057571 → w539435
def w480929 : Prop := w291650 → w041269 → w264529
def w531749 : Prop := w291650 → w210387 → w952416
def w725790 : Prop := w291650 → w041269 → w587797 → w293957 → w883295
def w507185 : Prop := w291650 → w452771 → w587797 → w107999 → w253275 →
  w539435 → w264529 → w952416 → w883295 → v631890

theorem w053145 (product : w107999) (absNorm : w253275) (w683469 : w057571)
    (w580392 : w587797) (ideal : w992108) (sized : w816804)
    (coprime : w465182) (quotient : w480929) (reduce : w531749)
    (infinite : w725790) (parts : w507185) : w823393 := fun w727006 w392772 residue denominator =>
  parts w727006 denominator w580392 product absNorm (coprime w727006 w392772 (ideal denominator) w683469)
    (quotient w727006 w392772) (reduce w727006 residue)
    (infinite w727006 w392772 w580392 (sized w392772 (ideal denominator)))

end w439130.v262029.w487073.v631890
