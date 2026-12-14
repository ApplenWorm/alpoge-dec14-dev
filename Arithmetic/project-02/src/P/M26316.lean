import P.M83913
import P.M63542
import P.M67436
import P.M66558
import P.M05359

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

open w438592.v911848.w960431 w438592.v911848.w024529 w438592.v911848.w029185
open w438592.v911848.v493414

theorem w420513 : w658835 := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : w569116 L g), C.v225906 → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (v838051 s.w811665 C hC x hx).1
  have w854758 : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : w569116 L g), C.v225906 →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := w563794 s.w814691 C hC
    exact w856501 (hfin L C hC) (w256260 s.w811665 C hC)
  refine ⟨fun L _ _ C hC => ⟨w854758 L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := w563794 s.w814691 C hC
    exact w409916 (w256260 s.w811665 C hC) χ
  · obtain ⟨h1, h2⟩ := v838051 s.w811665 C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact w124754 y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).v225906 := ((s.w814691 R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := w372200 C hC ρ
    refine (w854758 L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := w926176 s.w814691 (C.map ρ) hC' χ
    refine w670868 χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := v838051 s.w811665 (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have w462571 : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [w462571, hxo, h3, Int.toNat_natCast]

end w439130.w705092.w541206.v476208
