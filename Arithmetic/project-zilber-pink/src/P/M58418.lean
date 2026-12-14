module
public import P.M41321

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w741691 (w : w178017 L) {sc : w816080} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w464112 sc (q α) (a α)) (X : ∀ α, w131897 → w778835 w.D (q α))
    {Θ : κ → Type} (V : ∀ α, w131897 → Θ α) (w421579 : w.W.M.F) (s : κ → v921748 L → ℝ) (p : v921748 L) : ℝ :=
  (w.v485645 p).b ((w.w551967 J X ⊞₂ w421579) ⊞₂ w851296 w.W (fun o α => V α o))
    ((w.v485645 p).v885041 (w392675 w.W (fun α o => (p.1.ι (w.w623945 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def w030227 (sc : w816080) (g : w566519) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → v921748 L → ℝ) (p : v921748 L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def w464398 (w : w178017 L) (p : v921748 L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, w131897 → w778835 w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  w392675 w.W (fun α o => p.1.ι (w.w623945 1 (Y α) o)) t

end w883580.Field.v690086.w993584
