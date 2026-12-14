module
public import P.M43401
public import P.M51105

@[expose] public section

noncomputable section
namespace w439130.w250134
open MvPolynomial NumberField Module w351061
open w439130.v896959 (w627752)
open w439130.V.w618655 (w767388 v992012)

def w436634 (G : ℕ → ℕ) : Prop :=
  w767388 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, v992012 s q) → w129244 (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w627752 F ≤ J / G s →
        w604488 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        w136331 (fun f => t (β f)) a b < J / s

end w439130.w250134
