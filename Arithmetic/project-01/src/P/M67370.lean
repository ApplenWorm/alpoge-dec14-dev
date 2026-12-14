import Mathlib

set_option autoImplicit false
namespace w803620.w897264
open Set Submodule Pointwise
variable {k Ω R τ : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R]
theorem v294300 (T v w : Submodule k R) (q m a j r e : ℕ) : (T ^ (q * m) * v ^ a) ^ j * (T ^ (q * r) * (v ^ e * w)) = T ^ (q * (m * j + r)) * (v ^ (a * j + e) * w) := by ring
theorem w002082 [Fintype τ] [DecidableEq τ] (p : ℕ) (C : R →+ R) (lin : ∀ a b, C (a ^ p * b) = a * C b) (t : τ → Ω) (gen : ∀ c : Ω, ∃ h : (τ → Fin p) → Ω, c = ∑ α, h α ^ p * ∏ i, t i ^ (α i).1)
    (v w : Set R) (V : Submodule Ω R) (n : ℕ) (h : ∀ g ∈ span k (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * p) * (span k v ^ n * span k w), C g ∈ V) :
    ∀ g ∈ span Ω v ^ n * span Ω w, C g ∈ V := by
  have w097175 : ∀ (α : τ → Fin p) (s : Finset τ), ∏ i ∈ s, algebraMap Ω R (t i) ^ (α i).1 ∈ span k (insert 1 (range (algebraMap Ω R ∘ t))) ^ (s.card * p) := fun α s => by
    induction s using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]; exact one_le.1 le_rfl
    | cons i s hi ih =>
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (α i).2.le
      have := Submodule.mul_mem_mul (pow_mem_pow (span k (insert 1 (range (algebraMap Ω R ∘ t)))) (subset_span (.inr ⟨i, rfl⟩)) (α i).1)
        (pow_mem_pow (span k (insert 1 (range (algebraMap Ω R ∘ t)))) (subset_span (.inl rfl)) b)
      rw [one_pow, mul_one, ← pow_add, ← hb] at this
      rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm, pow_add]
      exact Submodule.mul_mem_mul this ih
  rw [span_pow v, span_mul_span] at h ⊢
  intro g hg
  suffices ∀ c : Ω, C (c • g) ∈ V by simpa using this 1
  induction hg using span_induction with
  | mem g hg =>
    intro c
    obtain ⟨a, rfl⟩ := gen c
    rw [Finset.sum_smul, map_sum]
    refine sum_mem fun α _ => ?_
    rw [Algebra.smul_def, map_mul (algebraMap Ω R), map_pow (algebraMap Ω R), map_prod (algebraMap Ω R), mul_assoc, lin, ← Algebra.smul_def]
    simp only [map_pow]
    exact V.smul_mem _ (h _ (Submodule.mul_mem_mul (w097175 α Finset.univ) (subset_span hg)))
  | zero => intro c; rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ a b => intro c; rw [smul_add, map_add]; exact add_mem (a c) (b c)
  | smul d x _ a => intro c; rw [smul_smul]; exact a _
end w803620.w897264
