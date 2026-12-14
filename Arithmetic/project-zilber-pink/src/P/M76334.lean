module
public import P.M04735
import P.M09226
import P.M00188
import P.M99878
import P.M45441

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w038385 {L : Type*} [w694147 L] (r : ℝ) (x y : w560912 L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [w694147 L]

theorem w038385.symm {r : ℝ} {x y : w560912 L} (h : w038385 r x y) : w038385 r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem w038385.trans {r r' : ℝ} {x y z : w560912 L} (h : w038385 r x y) (h' : w038385 r' y z) : w038385 (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem w038385.mono {r r' : ℝ} {x y : w560912 L} (h : w038385 r x y) (hr : r ≤ r') : w038385 r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem w038385.w927538 {r : ℝ} {x y : w560912 L} (h : w038385 r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [w560912.w927538 ht]
  exact h (a / t)

end Lat

variable {A : v746865} {d : v622112 A}

theorem w196591 {C : ℝ} (hA : d.w339979 C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.w152852 w ∧ w322661 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.v463997| ≤ 2 * δ ∧ w038385 (2 * δ) w y := by
  obtain ⟨θ, ⟨w965683, w801081⟩, hD⟩ := d.w277124 h.fin hδ
  have w472162 : δ ≠ 0 := hδ.ne'
  have w424931 : ∀ a, ((y.v189190 δ θ hδ).v933416 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [w560912.w328518, w560912.w722726]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨w554964, w700341⟩ := h.fin
  obtain ⟨hyT, w310462⟩ := h.range
  have hdist : dist ((y.v189190 δ θ hδ).v933416 (-θ)) y ≤ 2 * δ := by
    have hr := w560912.w756577 (θ := θ) hδ y
    rw [w280452, Real.sqrt_one, mul_one] at hr
    calc dist ((y.v189190 δ θ hδ).v933416 (-θ)) y
        ≤ dist ((y.v189190 δ θ hδ).v933416 (-θ)) (y.v189190 δ θ hδ) + dist (y.v189190 δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.v189190 δ θ hδ) := by
          rw [w560912.w287306 (w280452 A), dist_comm (y.v189190 δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg w965683]
          exact add_le_add w801081.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.v189190 δ θ hδ).v933416 (-θ), ⟨w554964.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (w424931 a).symm⟩
  · rw [w424931 a]
    exact w700341 _
  · rw [w424931 a, w424931 (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [w424931]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [w424931]
    exact w310462 _ (by linarith [hlo a])
  · have e := d.w179796 1 (-θ) (y.v189190 δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := w560912.w869930 (w280452 A) ((y.v189190 δ θ hδ).v933416 (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [w424931 a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end w883580
