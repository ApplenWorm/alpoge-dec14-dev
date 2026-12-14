module

public import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
variable {L : Type*} [w694147 L] {x : w560912 L}

theorem w401945 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : w615686 χ (v777704 S) = χ S := by
  have e1 : EqOn (fun a => χ ((v777704 S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [w340612, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((v777704 S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [w810909 S ha, sub_self]
  rw [w615686, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem w833468 {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : w560912 L) :
    w615686 χ (v470658 f w573381 ht x) = w615686 (fun S => χ (f S)) x := by
  simp only [w615686, w040377, ht]

theorem w989423 {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (v470658 f w573381 ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (w040377 f w573381 ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem w291656 (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem w121361 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (w291656 hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem w472563 {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := w508773 hx
  exact (w121361 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem w036336 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := w508773 hx
  exact (w121361 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem w717213 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    w615686 (fun S => χ S + ψ S) x = w615686 χ x + w615686 ψ x := by
  simp only [w615686, add_sub_add_comm]
  rw [integral_add (w472563 hx h₀) (w472563 hx h₀'),
    integral_add (w036336 hx χ) (w036336 hx ψ)]
  ring

theorem w090572 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    w615686 (fun S => χ S - ψ S) x = w615686 χ x - w615686 ψ x := by
  rw [eq_sub_iff_add_eq, ← w717213 hx (by simp [h₀, h₀']) h₀']
  simp

theorem w809385 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    w615686 (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, w615686 (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w615686]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact w717213 hx (h₀ i) (by simp [h₀])

theorem w489648 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    w615686 χ x = ∫ a, χ (x.step a) := by
  simp only [w615686, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using w036336 hx χ)
    (w472563 hx h₀)

theorem w062730 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : w615686 χ x ≤ w615686 ψ x := by
  simp only [w615686, ← h₁]
  exact add_le_add
    (setIntegral_mono (w472563 hx h₀) (w472563 hx h₀') le)
    (setIntegral_mono (w036336 hx χ) (h₁ ▸ w036336 hx ψ)
      fun a => sub_le_sub_right (le a) _)

end w560912
end w357961
