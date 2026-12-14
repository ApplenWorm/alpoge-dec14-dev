module
public import P.M98102
public import P.M51302
public import P.M20194
public import P.M12300
public import P.M88122
public import P.M03228
public import P.M40297

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w841915 (w : w178017 L) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.w231743 ω)
    (hc : w.w809109 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * (p.1 : 𝓞 L) + w858857 v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (w691000 : 1 ≤ Hn) (w463900 : Real.log Hn ≤ S) (w774704 : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.w809109 * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.w953472 δ fun P => ∀ hP : P ∈ w.w467740, ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
        (∀ v, w546321 (w.ι P hP) (w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
        (w904492.v749107 s).1 * (p.2 : w637941 P) = (w904492.v749107 s).2 * (p.1 : w637941 P) → ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
          dist (w.v040221 P x) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.v040221 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
  exact w400267.w704088 w ω hS hω hc hδ hδ₁ w858857 w557112 hap hH hp hoff w691000 w463900 w774704 hy hρ hB
    hΛ

end w883580.Field.v690086
