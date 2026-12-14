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
  have pos : ∫ a in Ioi (0 : ℝ), χ ((v777704 S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [w768250 S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [w429276 S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((v777704 S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [w810909 S ha, sub_self]
  rw [w615686, pos, neg]
  simp

theorem w833468 {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : w560912 L) : w615686 χ (v470658 f w573381 ht x) = w615686 (fun S => χ (f S)) x := by
  simp only [w615686, w040377, ht]

theorem w989423 {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (v470658 f w573381 ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem w121361 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem w472563 {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := w508773 hx
  refine (w121361 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem w036336 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := w508773 hx
  refine (w121361 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem w090572 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    w615686 (fun S => χ S - ψ S) x = w615686 χ x - w615686 ψ x := by
  simp only [w615686, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (w472563 hx h₀) (w472563 hx h₀'),
    integral_sub (w036336 hx χ) (w036336 hx ψ)]
  ring

theorem w809385 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    w615686 (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, w615686 (χ i) x := by
  simp only [w615686, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => w472563 hx (h₀ i),
    integral_finsetSum _ fun i _ => w036336 hx (χ i)]

theorem w489648 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : w615686 χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (w517048 hx χ h₀ h₁), compl_Ioi, w615686]
  simp only [h₁, sub_zero]

theorem w062730 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : w615686 χ x ≤ w615686 ψ x := by
  rw [← sub_nonneg, ← w090572 hx h₀' h₀, w489648 hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end w560912
end w357961
