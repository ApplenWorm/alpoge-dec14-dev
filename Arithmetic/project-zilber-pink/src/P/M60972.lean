module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace w469648
variable (ω : v052466)

theorem w987056 {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  rw [← Finset.sum_subset h (fun P _ hP => ω.supp P hP)]
  exact ω.w654244

theorem w953472.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.w953472 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.w953472 ε' Q' := by
  unfold v052466.w953472 at h ⊢
  rw [Finset.sum_filter] at h ⊢
  refine le_trans (Finset.sum_le_sum fun P hP => ?_) (h.trans hε)
  have h0 := ω.nonneg P
  have h1 := hQ P hP
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem w064037 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.w953472 0 Q := by
  unfold v052466.w953472
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_zero fun P hP => ?_).le
  simp [h P hP]

theorem w953472.v873474 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.w953472 ε Q) (h' : ω.w953472 ε' Q') :
    ω.w953472 (ε + ε') fun P => Q P ∧ Q' P := by
  unfold v052466.w953472 at h h' ⊢
  rw [Finset.sum_filter] at h h' ⊢
  have hs := add_le_add h h'
  rw [← Finset.sum_add_distrib] at hs
  refine le_trans (Finset.sum_le_sum fun P _ => ?_) hs
  have h0 := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem w600634 {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.w953472 (ε i) (Q i)) : ω.w953472 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact w064037 ω fun P _ i hi => by simp at hi
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine w953472.mono ω (w953472.v873474 ω (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl fun P _ hP i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hP.1
    · exact hP.2 i hi'

theorem w868299 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  calc ∑ P ∈ ω.S, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * B :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P hP) (ω.nonneg P)
    _ = B := by rw [← Finset.sum_mul, ω.w654244, one_mul]

end w469648
end w883580
