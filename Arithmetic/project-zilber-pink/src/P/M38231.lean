module
public import P.M48425
public import P.M32419

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w110426
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}

theorem w093708 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : w131897) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.w605991 β N').choose_spec (v724479 Y 0 o) (v724479 Y 0 o) (v724479 (w.w116540 Y N') 2 o)
    (v724479 (w.w116540 Y N') 1 o)).mpr rfl

theorem w789059 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : w131897) :
    T.H * T.w249891 β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (w093708 T β (N' := N') o)
  rw [show T.w249891 β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem w682983 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : w131897}
    (h₁ : T.w174256 β N' (false, u) o = T.w174256 β N' (false, u) o')
    (h₂ : T.w174256 β N' (true, u + T.u P) o = T.w174256 β N' (true, u + T.u P) o') :
    w886509 (w.w451229 Y N') o = w886509 (w.w451229 Y N') o' := by
  change T.U β N' o + u * T.w249891 β N' o = T.U β N' o' + u * T.w249891 β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.w249891 β N' o = T.U' β N' o' + (u + T.u P) * T.w249891 β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.w898751 P hP (by rw [h, map_zero])
  have e₁ := w789059 T β (N' := N') o
  have e₂ := w789059 T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.w249891 β N' o = T.w249891 β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.w365126 β N' o = T.w365126 β N' o' := w.w289593 β ha
  have hU' : T.w246095 β N' o = T.w246095 β N' o' := w.w289593 β hb
  exact T.w945478 β hY hN o o' (by rw [v908891, hU, hU'])

end w883580.Field.v690086.w110426
