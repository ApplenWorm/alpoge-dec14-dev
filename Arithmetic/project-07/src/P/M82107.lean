module
public import P.M50243
public import P.M69482

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

def w036980 (L₁ L₂ : PeriodPair) : AddSubgroup ℂ where
  carrier := {β | ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice}
  add_mem' {a b} ha hb ω hω := by
    simpa [add_mul] using add_mem (ha ω hω) (hb ω hω)
  zero_mem' ω _ := by simp
  neg_mem' {a} ha ω hω := by
    simpa [neg_mul] using neg_mem (ha ω hω)

def w831277 (W : WeierstrassCurve ℂ) (p : ℕ)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

open Classical in
noncomputable def w496457 {W₁ W₂ : WeierstrassCurve ℂ} {p : ℕ}
    (e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point) (e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun i j =>
    if h : ∃ b, e₂ b = f (e₁ (Pi.single j 1)) then Classical.choose h i else 0

end w387988
