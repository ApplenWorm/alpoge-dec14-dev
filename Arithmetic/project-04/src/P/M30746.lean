import Mathlib
set_option autoImplicit false
namespace w740347.w196953.w915899
open Submodule Finset
variable (k : Type) {L σ ι : Type} [Field k] [Field L] [Algebra k L] [Fintype σ] [Fintype ι] (z : σ → L) {a b p e : ℕ} {x y d : L}
def v005914 (N : ℕ) : Set L := (fun α : σ → ℕ => ∏ i, z i ^ α i) '' {α | ∑ i, α i ≤ N}
def Q (N : ℕ) : Submodule k L := span k (v005914 z N)
theorem w177285 (N : ℕ) : (v005914 z N).Finite := by
  classical exact ((Set.finite_Iic fun _ => N).subset fun α h i => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h).image _
variable {k z}
theorem w346168 (h : x ∈ Q k z a) (h' : y ∈ Q k z b) : x * y ∈ Q k z (a + b) :=
  ((span_mul_span _ _ _).trans_le (span_mono (by
    rintro _ ⟨_, ⟨α, u, rfl⟩, _, ⟨β, v, rfl⟩, rfl⟩
    exact ⟨α + β, (sum_add_distrib (f := α) (g := β)).trans_le (add_le_add u v), by simp only [Pi.add_apply, pow_add, prod_mul_distrib]⟩))) (mul_mem_mul h h')
theorem w070959 : 1 ∈ Q k z a := subset_span ⟨0, by simp, by simp⟩
theorem w537510 (h : x ∈ Q k z a) : x ∈ Q k z (a + b) := mul_one x ▸ w346168 h w070959
theorem w951635 (h : x ∈ Q k z b) : x ∈ Q k z (a + b) := one_mul x ▸ w346168 w070959 h
theorem w287573 (h : x ∈ Algebra.adjoin k (Set.range z)) : ∃ e, x ∈ Q k z e := by
  classical
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨1, subset_span ⟨Pi.single i 1, by simp, by simp [Pi.single_apply]⟩⟩
  | algebraMap c => exact ⟨0, Algebra.algebraMap_eq_smul_one (A := L) c ▸ smul_mem _ c w070959⟩
  | add _ _ _ _ u v => exact ⟨_, add_mem (w537510 u.choose_spec) (w951635 v.choose_spec)⟩
  | mul _ _ _ _ u v => exact ⟨_, w346168 u.choose_spec v.choose_spec⟩
theorem den {V : Submodule k L} (f : V.FG) : (∀ x ∈ V, x ∈ IntermediateField.adjoin k (Set.range z)) →
    ∃ d e, d ≠ 0 ∧ d ∈ Q k z e ∧ ∀ x ∈ V, d * x ∈ Q k z e := by
  obtain ⟨s, rfl⟩ := f
  induction s using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, 0, one_ne_zero, w070959, by simp⟩
  | cons x s _ ih =>
    rw [coe_cons]
    intro h
    obtain ⟨d, e, d0, d1, d2⟩ := ih fun y m => h y (span_mono (Set.subset_insert _ _) m)
    obtain ⟨d', e', c0, c1, c2⟩ : ∃ d e, d ≠ 0 ∧ d ∈ Q k z e ∧ d * x ∈ Q k z e := by
      obtain ⟨r, u, t, v, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (h x (subset_span (Set.mem_insert _ _)))
      obtain rfl | w := eq_or_ne t 0
      · exact ⟨1, 0, one_ne_zero, w070959, by simp⟩
      · exact ⟨t, _, w, w537510 (w287573 v).choose_spec, by rw [mul_div_cancel₀ _ w]; exact w951635 (w287573 u).choose_spec⟩
    refine ⟨_, _, mul_ne_zero d0 c0, w346168 d1 c1, fun y m => ?_⟩
    obtain ⟨c, y, n, rfl⟩ := mem_span_insert.1 m
    rw [mul_add, mul_smul_comm, mul_assoc, mul_right_comm d d' y]
    exact add_mem (smul_mem _ c (w346168 d1 c2)) (w346168 (d2 y n) c1)
theorem w881258 (hp : p.Prime) [CharP k p] [FiniteDimensional k L] (x : L) : Algebra.trace k L (x ^ p) = Algebra.trace k L x ^ p := by
  have := Fact.mk hp
  by_cases s : Algebra.IsSeparable k L
  · apply (algebraMap k (AlgebraicClosure k)).injective
    simp only [map_pow, trace_eq_sum_embeddings, sum_pow_char]
  · simp [Algebra.trace_eq_zero_of_not_isSeparable s, hp.ne_zero]
theorem v757872 [FiniteDimensional k L] [Algebra.IsSeparable k L] : ∃ (n : ℕ) (m m' : Fin n → L),
    ∀ x, x = ∑ l, algebraMap k L (Algebra.trace k L (m l * x)) * m' l :=
  let b := Module.finBasis k L
  let b' := (Algebra.traceForm k L).dualBasis (traceForm_nondegenerate k L) b
  ⟨_, b, b', fun x => (b'.sum_repr x).symm.trans (sum_congr rfl fun l _ => by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.smul_def, mul_comm (b l)]; rfl)⟩
variable {C τ : L →+ L} (hp : p.Prime) (lin : ∀ a b, C (a ^ p * b) = a * C b)
  (mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0)
include hp lin mon
theorem w005662 [CharP k p] [PerfectField k] (h : x ∈ Q k z (a * p)) : C x ∈ Q k z a := by
  have := ExpChar.prime (R := k) hp
  induction h using span_induction with
  | mem _ h =>
    obtain ⟨α, u, rfl⟩ := h
    have : ∏ i, z i ^ α i = (∏ i, z i ^ (α i / p)) ^ p * ∏ i, z i ^ (α i % p) := by
      simp only [← prod_pow, ← prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod']
    beta_reduce
    rw [this, lin, mon fun i => ⟨_, Nat.mod_lt _ hp.pos⟩]
    split_ifs
    · exact (mul_one (∏ i, z i ^ (α i / p))).symm ▸ subset_span ⟨_, Nat.le_of_mul_le_mul_right (((sum_mul _ _ _).trans_le
        (sum_le_sum fun i _ => Nat.div_mul_le_self _ _)).trans u) hp.pos, rfl⟩
    · simp
  | zero => simp
  | add _ _ _ _ u v => exact map_add C _ _ ▸ add_mem u v
  | smul c _ _ u =>
    obtain ⟨c, rfl⟩ := surjective_frobenius k p c
    rw [Algebra.smul_def, frobenius_def, map_pow, lin, ← Algebra.smul_def]
    exact smul_mem _ c u
theorem v537254 [DecidableEq σ] [CharP k p] [PerfectField k] (gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1) (A : Subring L)
    (t1 : ∀ a ∈ A, ∀ x, τ (a * x) = a * τ x) (t2 : ∀ x, τ (x ^ p) = τ x ^ p) (w823203 : ∀ x, τ x ∈ A) (hz : ∀ i, z i ∈ A) {m m' : ι → L}
    (w748634 : ∀ x, x = ∑ l, τ (m l * x) * m' l) {U : Submodule k L} (u1 : 1 ∈ U) (w780697 : ∀ l, m l ∈ U ∧ m' l ∈ U)
    (h : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, d * τ (a * (b * c)) ∈ Q k z e) (l : a ≤ p) (g : x ∈ U ^ a * U) : d ^ 3 * C x ∈ Q k z (e * 3) * U := by
  have w130284 : ∀ x, τ (C x) = C (τ x) := fun x => by
    obtain ⟨h, rfl⟩ := gen x
    simp only [map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [lin, mul_comm (_ ^ p), t1 _ (prod_mem fun i _ => pow_mem (hz i) _), t2, mul_comm _ (_ ^ p), lin, mon]
    split_ifs <;> simp
  have r : ∀ n x, x ∈ U ^ n → ∀ l, d ^ (n + 1) * τ (m l * x) ∈ Q k z (e * (n + 1)) := fun n x u => by
    induction u using Submodule.pow_induction_on_left' with
    | algebraMap c => exact fun l => by simpa [Algebra.smul_def] using h _ (w780697 l).1 _ (smul_mem _ c u1) _ u1
    | add x y i _ _ u v => exact fun l => by rw [mul_add (m l), map_add, mul_add (d ^ _)]; exact add_mem (u l) (v l)
    | mem_mul c v i x _ u =>
      intro l
      rw [w748634 x, mul_sum, mul_sum, map_sum, mul_sum]
      refine sum_mem fun j _ => ?_
      rw [mul_left_comm c, mul_left_comm (m l), t1 _ (w823203 _), pow_succ, mul_mul_mul_comm, Nat.mul_succ]
      exact w346168 (u j) (h _ (w780697 l).1 _ v _ (w780697 j).2)
  rw [w748634 (C x), mul_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have := mul_mem_mul (pow_mem_pow U (w780697 j).1 n) (mul_mem_mul g (pow_mem_pow U u1 (2 * n + 1 - a)))
  rw [← pow_succ, ← pow_add, ← pow_add, one_pow, mul_one] at this
  have := r _ _ this j
  rw [show n + (a + 1 + (2 * n + 1 - a)) + 1 = 3 * (n + 1) by omega, ← mul_assoc (m j), ← pow_succ', ← mul_assoc e, pow_mul] at this
  rw [← mul_assoc, ← lin (m j), w130284, ← lin]
  exact mul_mem_mul (w005662 hp lin mon this) (w780697 j).2
end w740347.w196953.w915899
