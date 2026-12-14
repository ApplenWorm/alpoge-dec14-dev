module
public import P.M66442

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module

def w316916 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData), w628910 D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.w670745 D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.v294081 F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), w596018.w223183 P V.coord y →
    w596018.w223183 P ω z →
    Height.logHeight z / finrank k F ≤ V.w371612 D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def w232677 : Prop := w351061.w818979 → w316916

end w439130.V.w052580
