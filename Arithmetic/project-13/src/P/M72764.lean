import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def w322426 (i : Fin s) (v : v973332 (fun _ : ι => n)) : v973332 (w198376 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def w402490 (i : Fin s) : v129527 (w080701.w702044 p) (fun _ : ι => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p)
    (w198376 ι κ φ n s) :=
  rename (w322426 (κ := κ) (φ := φ) n i)
def w660607 : w300491 p (w534253 ι κ φ s) (v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) :=
  w317477 p (w198376 ι κ φ n s) (w080701.w702044 p)
def w835798 (i : Fin s) : w300491 p ι (v129527 (w080701.w702044 p) (w198376 ι κ φ n s)) :=
  fun l => w660607 (κ := κ) (φ := φ) (n := n) p (.inl l) - w660607 (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end w439130.w949381
