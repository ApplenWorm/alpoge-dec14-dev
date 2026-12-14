module
public import P.M57794
public import P.M52716
public import P.M40719
public import P.M88700
public import P.M94349
public import P.M72056

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w446707 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.w555175 k), E.H ≤ H → E.w932892 (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.w152852 (z v)) → (∀ v, ∃ R : ℕ, w904492.w327685 (z v) R) → ∀ b : ℕ, 1 ≤ b →
      v231836 h E (w278077 h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (w322504.w553964 ((z v).step (a : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        v231836 h E (w278077 h z (2 * b)) (2 * b) := by
  obtain ⟨C, w819175, hC⟩ := w271932 h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E w271495 hoff z hf hint b hb
  have hfu : ∀ v, h.w152852 (w278077 h z b v) := fun v => w798341.w451686 h (z v) (hf v) _
  have hfz : ∀ v, h.w152852 (w278077 h z (2 * b) v) := fun v => w798341.w451686 h (z v) (hf v) _
  have hwu : h.W.v968609 (v515891 h (w278077 h z b) (2 * b)) :=
    w222217.w158285 h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.v968609 (v515891 h (w278077 h z (2 * b)) (2 * b)) :=
    w222217.w158285 h.toExt _ fun p => (hfz p.1).2 _
  have w424931 := hC E w271495 hoff (2 * b) (by omega) (w278077 h z (2 * b)) (w278077 h z b) hwz hwu
  have hrange := w815381 h E hoff (w278077 h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact w798341.w755830 h (z v) hR b) hfu
  have hlen := w798341.w341204 h z b
  rw [hrange] at w424931
  push_cast at w424931
  have w463900 : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [w463900] at w424931
  have w055743 : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end w920300.v493898.w704916
