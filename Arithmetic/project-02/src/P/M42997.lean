import P.M00535

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

def w852828 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → v608917 p) (x x' x'' : w689164 (w667447 ι V)),
  x.eval (v753862 p dep N y) = (w938566 p dep N y x).dualAnnihilator ∧
  w957111 p dep N y x x' = w953118 p dep N y x x' ∧
  0 ≤ w957111 p dep N y x x' ∧ w957111 p dep N y x x' ≤ 1 ∧
  (w938566 p dep N y x' ≤ w938566 p dep N y x → w957111 p dep N y x x' = 0) ∧
  w957111 p dep N y x x'' ≤ w957111 p dep N y x x' + w957111 p dep N y x' x'' ∧
  w957111 p dep N y x (x' ⊓ x'') ≤ w957111 p dep N y x x' + w957111 p dep N y x x'' ∧
  w957111 p dep N y (x ⊔ x') x'' ≤ w957111 p dep N y x x'' + w957111 p dep N y x' x''

def w777653 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → v608917 p) (v : V) (θ : ℝ) (x' : w689164 (w667447 ι V)) (F : v129527 (w080701.w702044 p) dep),
  ev (w080701.w702044 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ w240864 p dep (w080701.w702044 p) 1 (θ * N), ∃ h : F * G ∈ w722469 p dep (w080701.w702044 p) N,
      (⟨F * G, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈ w938566 p dep N y x') →
  (Module.finrank (w080701.w702044 p) (w240864 p dep (w080701.w702044 p) 1 (θ * N)) : ℝ) /
      Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) ≤
    w957111 p dep N y (.atom (.t v Finset.univ θ)) x'

def w609834 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → v608917 p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  w084218 dep (w080701.w702044 p) y (w502878 T) θ ≤ w084218 dep (w080701.w702044 p) y' (w502878 T') θ

end w439130.w906888.v285448
