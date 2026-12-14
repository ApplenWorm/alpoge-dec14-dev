import P.M44652

section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

def w921185 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    v129527 K (fun _ : ι × Fin d => n) →ₐ[K] v129527 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* v129527 K (fun _ : ι × Fin d => n)) (c q.2 a) * w317477 p
        (fun _ : ι × Fin d => n) K (q.1, a))

end w439130
