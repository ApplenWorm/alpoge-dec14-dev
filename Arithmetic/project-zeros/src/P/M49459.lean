module

public import Mathlib

@[expose] public section

namespace w920300.w124839.w850225

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem w627635 (t : ι → Finset α) (p g : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∏ k, g k (c k) =
      ∏ k, ∑ o ∈ t k, p k o * g k o := by
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib.symm

theorem w793750 (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) :
    ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := by
  have h := w627635 t p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, hp1] at h
  exact h

theorem w453063 (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1)
    (i : ι) (f : α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * f (c i) = ∑ o ∈ t i, p i o * f o := by
  have h := w627635 t p (fun k o => if k = i then f o else 1)
  have e1 : ∀ c : ι → α, (∏ k, (if k = i then f (c k) else 1)) = f (c i) := fun c => by
    simp [Finset.prod_ite_eq']
  simp only [e1] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk, hp1]
  · simp

theorem w749010 (t : ι → Finset α) (p : ι → α → ℝ)
    (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) {i l : ι} (w425870 : i ≠ l) (f h : α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (f (c i) * h (c l)) =
      (∑ o ∈ t i, p i o * f o) * ∑ o ∈ t l, p l o * h o := by
  have H := w627635 t p
    (fun k o => (if k = i then f o else 1) * (if k = l then h o else 1))
  have e1 : ∀ c : ι → α, (∏ k, ((if k = i then f (c k) else 1) * (if k = l then h (c k) else 1))) =
      f (c i) * h (c l) := fun c => by
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  simp only [e1] at H
  rw [H, Fintype.prod_eq_mul i l w425870]
  · simp [w425870, w425870.symm]
  · intro k hk
    simp [hk.1, hk.2, hp1]

theorem w416813 (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1)
    (a : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, a i (c i) = ∑ i, ∑ o ∈ t i, p i o * a i o := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => w453063 t p hp1 i (a i)

theorem w669420 (t : ι → Finset α) (p : ι → α → ℝ)
    (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) (a b : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l)) =
      (∑ i, ∑ o ∈ t i, p i o * a i o) * (∑ l, ∑ o ∈ t l, p l o * b l o) -
        ∑ i, (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t i, p i o * b i o) +
        ∑ i, ∑ o ∈ t i, p i o * (a i o * b i o) := by
  have w354342 : ∀ c : ι → α, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l)) =
      ∑ i, ∑ l, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) := fun c => by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  have key : ∀ i l, ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) =
      (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t l, p l o * b l o) +
        (if i = l then ∑ o ∈ t i, p i o * (a i o * b i o) -
          (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t i, p i o * b i o) else 0) := by
    intro i l
    by_cases w425870 : i = l
    · subst w425870
      rw [if_pos rfl, w453063 t p hp1 i (fun o => a i o * b i o)]
      ring
    · rw [if_neg w425870, add_zero, w749010 t p hp1 w425870 (a i) (b l)]
  calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l))
      = ∑ i, ∑ l, ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) := by
        rw [Finset.sum_congr rfl fun c _ => w354342 c, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_sub_distrib, Finset.sum_mul_sum]
        ring

theorem w603847 {γ β : Type*} (s : Finset γ) (A : Finset β) (P : γ → ℝ)
    (f : β → γ → ℝ) : ∑ c ∈ s, P c * ∑ x ∈ A, f x c = ∑ x ∈ A, ∑ c ∈ s, P c * f x c := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem w661390 {γ : Type*} (s : Finset γ) (P : γ → ℝ) (L : ℝ) (f : γ → ℝ) :
    ∑ c ∈ s, P c * (L * f c) = L * ∑ c ∈ s, P c * f c := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end w920300.w124839.w850225
