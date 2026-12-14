module
public import P.M99136

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w075803
open Polynomial NumberField Height Module w439130.w642147.Frame

def w285852 : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  w001743 (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def w353090 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    w997543 (∏ j, (X - C (e j))) ≤ η → w313817 (∏ j, (X - C (e j))) 0 ≤ η →
      w313817 (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + w313817 (∏ j, (X - C (e j))) t)

def w551128 : Prop := w208737 → w285852 → w353090

def w279831 : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def w751611 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def w133642 : Prop :=
  w353090 → w279831 → w592138 → w426938 → w751611 → w521816

end w439130.w642147.Frame.w075803
