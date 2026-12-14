import P.M79422

noncomputable section
namespace w439130.w618655.w497509
open w902588
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v511322 (P : w877358 k K) : P.v121985 (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold w877358.v121985 w877358.w600707
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem w252390 : w902588.v964276 k (0 : K) = 0 := by
  have h : (Function.support fun P : w877358 k K => P.v121985 (0 : K)) = ∅ := by
    ext P; simp [v511322]
  unfold w902588.v964276 v211053.v588356
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [v511322]

theorem w985197 (D : v211053 k K) (s : Finset (w877358 k K)) (hs : D.support ⊆ s) :
    D.w438562 = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem w445574 (D : v211053 k K) (s : Finset (w877358 k K)) (hs : D.support ⊆ s) :
    D.v957260 = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem w785571 (D : v211053 k K) : 0 ≤ D.w438562 := by
  rw [w985197 D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem w284546 (f : K) : (w668302 k f : ℤ) = (w902588.v964276 k f).w438562 :=
  Int.toNat_of_nonneg (w785571 _)

theorem w027017 : w668302 k (0 : K) = 0 := by
  unfold w668302
  rw [w252390]
  simp [v211053.w438562]

variable [w030724 k K] (L : w325526)
include L

theorem v432712 {f : K} (hf : f ≠ 0) (P : w877358 k K) : w902588.v964276 k f P = P.v121985 f := by
  have h : (Function.support fun P : w877358 k K => P.v121985 f).Finite := L.w907986 k K f hf
  unfold w902588.v964276 v211053.v588356
  rw [dif_pos h]
  rfl

theorem v728558 {f : K} (hf : f ≠ 0) {P : w877358 k K} (h : P.v121985 f ≠ 0) :
    P ∈ (w902588.v964276 k f).support := by
  rw [Finsupp.mem_support_iff, v432712 L hf]; exact h

theorem w524193 {f : K} (hf : f ≠ 0) (s : Finset (w877358 k K))
    (hs : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s) :
    (w668302 k f : ℤ) = ∑ P ∈ s, max 0 (-P.v121985 f) := by
  rw [w284546, w985197 _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [v432712 L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, v432712 L hf] at hP
    exact hs P hP

theorem w489917 {f : K} (hf : f ≠ 0) (s : Finset (w877358 k K))
    (hs : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.v121985 f) = ∑ P ∈ s, max 0 (-P.v121985 f) := by
  have h0 : (w902588.v964276 k f).v957260 = 0 := L.w962636 k K f hf
  rw [w445574 _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, v432712 L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, w902588.v964276 k f P = ∑ P ∈ s, (max 0 (P.v121985 f) - max 0 (-P.v121985 f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [v432712 L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem w926864 {f : K} (hf : f ≠ 0) (P : w877358 k K) : P.v121985 f⁻¹ = -P.v121985 f := by
  have h := L.w633397 k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.v121985 (1 : K) = 0 := by
    have := L.w041664 k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end w439130.w618655.w497509
