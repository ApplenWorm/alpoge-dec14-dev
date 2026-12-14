module

public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace w920300.v335278.w149180


variable {S G : Type*} [CommRing S] [Group G] [Finite G] [MulSemiringAction G S]

open scoped Pointwise

theorem w048723 {Q : Ideal S} [Q.IsPrime] {n : ℕ} {g : G}
    (h : ∀ y : S, g • y - y ^ n ∈ Q) : g • Q = Q := by
  have hn : n ≠ 0 := by
    rintro rfl
    have h0 := h 0
    rw [smul_zero, pow_zero, zero_sub, neg_mem_iff] at h0
    exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one Q).2 h0)
  apply smul_eq_of_smul_le
  intro x hx
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hx
  have h2 : (g⁻¹ • x) ^ n ∈ Q := Q.pow_mem_of_mem hx n (Nat.pos_of_ne_zero hn)
  have h3 := Q.add_mem (h (g⁻¹ • x)) h2
  rwa [sub_add_cancel, smul_inv_smul] at h3

theorem w216536 {Q : Ideal S} [Q.IsPrime] {n : ℕ} {g₀ g : G}
    (h₀ : ∀ y : S, g₀ • y - y ^ n ∈ Q) :
    (∀ y : S, g • y - y ^ n ∈ Q) ↔ g₀⁻¹ * g ∈ Q.inertia G := by
  have w686030 : g₀ • Q = Q := w048723 h₀
  have hQ : g₀⁻¹ • Q = Q := by rw [inv_smul_eq_iff, w686030]
  have key : ∀ r ∈ Q, g₀⁻¹ • r ∈ Q := fun r hr => by
    rw [← hQ]; exact Ideal.smul_mem_pointwise_smul _ _ _ hr
  have w415429 : ∀ r ∈ Q, g₀ • r ∈ Q := fun r hr => by
    rw [← w686030]; exact Ideal.smul_mem_pointwise_smul _ _ _ hr
  rw [Ideal.mem_inertia]
  constructor
  · intro hg y
    have h1 := key _ (sub_mem (hg y) (h₀ y))
    rwa [sub_sub_sub_cancel_right, smul_sub, inv_smul_smul, ← mul_smul] at h1
  · intro hi y
    have h1 := Q.add_mem (w415429 _ (hi y)) (h₀ y)
    rwa [smul_sub, mul_smul, smul_inv_smul, sub_add_sub_cancel] at h1

end w920300.v335278.w149180
