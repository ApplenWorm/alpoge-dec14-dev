module
public import P.M62837
public import P.M27182
public import P.M41742
public import P.M34102
public import P.M07097
public import P.M26028
public import P.M20613
public import P.M54693

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w683103 (E : h.w555175 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.v968609 (w868010 E s n e) := by
  unfold w868010 w211527
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

theorem w709819 (E : h.w555175 k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, w904492.w327685 (E.z v) (m * s v)) (e : ℕ) : w868010 E s (-(m : ℤ)) e = ⊤ := by
  simp only [w868010, w211527]
  refine iInf_eq_top.mpr fun v => ?_
  have w424931 : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [w424931, w904492.w800802]
  apply v747052.Sub.v012573
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (w904492.w879700 (E.det v) e)

def w916282 (E : h.w555175 k) (R : Fin k → ℕ) (hR : ∀ v, w904492.w327685 (E.z v) (R v)) : w904492.v999155 h.W.M k where
  g := E.g
  det := E.det
  w560302 := E.w560302
  z := E.z
  R := R
  int := hR

theorem w633004 (E : h.w555175 k) (R : Fin k → ℕ) (hR : ∀ v, w904492.w327685 (E.z v) (R v))
    (h₀ : E.w932892 (0, 1)) : (w916282 E R hR).v892529 (0, 1) = E.v892529 (0, 1) := by
  have h₀' : (w916282 E R hR).w932892 (0, 1) := h₀
  rw [← w904492.v999155.w775319 _ h₀', ← w904492.v999155.w775319 _ h₀]
  have key := w904492.w519466 E.tov999155 (w916282 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [w916282]⟩) (fun v => by simp [w916282])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem w066382 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) : h.w152852 (E.v892529 (0, 1)) := by
  exact w888500.w893040 h E h₀

theorem w390988 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, w904492.w327685 (E.z v) (m * s v)) : w904492.w327685 (E.v892529 (0, 1)) (m * ∑ v, s v) := by
  have key := w904492.v999155.w093978 (w916282 E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (w916282 E (fun v => m * s v) hm).w932892 (0, 1) := h₀
  rw [w904492.v999155.w775319 _ h₀', w633004 E _ hm h₀] at key
  have w181890 : (w916282 E (fun v => m * s v) hm).w492462 = m * ∑ v, s v := by
    simp [w904492.v999155.w492462, w916282, Finset.mul_sum]
  rwa [w181890] at key

theorem w777859 {y : h.W.M.F} {R : ℕ} (hy : w904492.w327685 y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.w445346 (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.w415814]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.w896942]

theorem w464840 {y : h.W.M.F} (hy : h.w152852 y) {R : ℕ} (hR : w904492.w327685 y R) :
    h.v319926 y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.w445346 (y.step i) := by
  show -∫ a, h.w445346 (y.step a) = _
  rw [hR.w266065 (fun S => h.w445346 S) h.w896942 h.w415814]

theorem w927633 (S : h.W.M.Sub Unit) : w322504.w553964 S ≤ 1 := by
  calc _ ≤ w322504.w553964 (⊤ : h.W.M.Sub Unit) := w322504.w367611.monotone le_top
    _ = 1 := by rw [w322504.w038050, h.W.mass]; simp

end w569962
end w883580.Field
