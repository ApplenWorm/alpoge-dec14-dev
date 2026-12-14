import Mathlib
set_option autoImplicit false

namespace w803620.w382974
open Submodule Set
variable {k E K σ τ ι : Type} [Field k] [Field E] [Field K]
theorem v042171 [Algebra k K] (f : (⊤ : IntermediateField k K).FG) : ∃ (τ : Type) (_ : Fintype τ) (t : τ → K), IsTranscendenceBasis k t := by
  obtain ⟨S, h⟩ := f
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set K)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun a => isAlgebraic_algebraMap (⟨a, h.ge trivial⟩ : IntermediateField.adjoin k (S : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := k) (S : Set K)
  exact ⟨t, (S.finite_toSet.subset a).fintype, _, b⟩
theorem v121055 [Algebra k K] [Finite σ] {z : σ → K} (h : IsTranscendenceBasis k z) : (⊤ : IntermediateField k (IntermediateField.adjoin k (range z))).FG ∧
    IsTranscendenceBasis k fun i => (⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (range z)) :=
  ⟨IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (finite_range z))),
    .of_comp (IntermediateField.val _) Subtype.val_injective h⟩
theorem w479638 [Algebra E K] (b : Module.Basis ι E K) {d : K} (d0 : d ≠ 0) : span E (range fun i => d * b i) = ⊤ := by
  rw [show (range fun i => d * b i) = LinearMap.mulLeft E d '' range b from range_comp _ _, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top]
  exact fun x => ⟨d⁻¹ * x, mul_inv_cancel_left₀ d0 x⟩
theorem w796661 [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K] {M : Submodule k K} (f : M.FG) : (span E (M : Set K)).FG :=
  f.imp fun S h => by rw [← h, span_span_of_tower]
variable [Fintype σ]
theorem co {W : ValuationSubring K} (a ν : W) (Z : σ → W) (s : ℕ) (α : σ → ℕ) : ((a ^ s * (∏ i, Z i ^ α i) * ν : W) : K) = (a : K) ^ s * (∏ i, (Z i : K) ^ α i) * ν := by
  have : W.subtype (a ^ s * (∏ i, Z i ^ α i) * ν) = W.subtype a ^ s * (∏ i, W.subtype (Z i) ^ α i) * W.subtype ν := by simp only [map_mul, map_pow, map_prod]
  exact this
theorem w395834 [Algebra E K] [DecidableEq σ] {p : ℕ} (z : σ → E) (μ : ι → K) (C : K →+ K) (gen : ∀ e : E, ∃ h : (σ → Fin p) → E, e = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b) (mon : ∃ b, C b = 1) (top : ⊤ ≤ span E (range μ)) {c : K} (c0 : c ≠ 0) (U : Submodule E K)
    (h : ∀ (α : σ → Fin p) i, C (c * (∏ j, algebraMap E K (z j) ^ (α j).1) * μ i) ∈ U) : ⊤ ≤ U := fun y _ => by
  have key : ∀ x ∈ span E (range μ), ∀ e : E, C (c * e • x) ∈ U := fun x m => by
    induction m using span_induction with
    | mem x m =>
      obtain ⟨i, rfl⟩ := m
      intro e
      obtain ⟨a, rfl⟩ := gen e
      rw [Finset.sum_smul, Finset.mul_sum, map_sum]
      refine U.sum_mem fun α _ => ?_
      convert U.smul_mem (a α) (h α i) using 1
      rw [Algebra.smul_def (a α), ← lin, Algebra.smul_def]
      simp only [map_mul, map_pow, map_prod]
      exact congrArg C (by ring)
    | zero => simp
    | add x y _ _ a b => exact fun e => by rw [smul_add, mul_add, map_add]; exact add_mem (a e) (b e)
    | smul r x _ a => exact fun e => by rw [smul_smul]; exact a _
  obtain ⟨b, hb⟩ := mon
  have := key (c⁻¹ * (y ^ p * b)) (top trivial) 1
  rwa [one_smul, mul_inv_cancel_left₀ c0, lin, hb, mul_one] at this
theorem w883369 [Algebra k K] (G : Submodule k K) (w ν : K) (Z : σ → K) (s : ℕ) (h1 : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → w * (∏ i, Z i ^ α i) * 1 ∈ G)
    (h2 : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → w * (∏ i, Z i ^ α i) * ν ∈ G) (j : ℕ) (α : σ → ℕ) (l : ∀ i, α i ≤ s * (j + 1)) : w ^ (j + 1) * (∏ i, Z i ^ α i) * ν ∈ G ^ (j + 1) := by
  induction j generalizing α with
  | zero => simpa using h2 α fun i => by simpa using l i
  | succ j ih =>
    rw [pow_succ G]
    convert Submodule.mul_mem_mul (ih (fun i => α i - s) fun i => Nat.sub_le_of_le_add (l i)) (h1 (fun i => min (α i) s) fun i => min_le_right _ _) using 1
    rw [show ∏ i, Z i ^ α i = (∏ i, Z i ^ (α i - s)) * ∏ i, Z i ^ min (α i) s by simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.sub_add_min_cancel]]
    ring
theorem w923779 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype τ] {h ν : Γ} (h1 : 1 ≤ h) {Z : τ ⊕ σ → Γ} (a : ∀ i, Z (.inl i) ≤ 1) (b : ∀ i, Z (.inr i) ≤ h) {l : ℕ}
    (n : ν ≤ h ^ l) {α : τ ⊕ σ → ℕ} (c : ∀ i, α i ≤ l + 1) : (∏ i, Z i ^ α i) * ν * (h⁻¹ ^ (Fintype.card σ + 1)) ^ (l + 1) ≤ h⁻¹ := by
  have h0 : h ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have p : ∏ i, Z i ^ α i ≤ 1 * (h ^ (l + 1)) ^ Fintype.card σ := by
    rw [Fintype.prod_sum_type]
    exact mul_le_mul' (Finset.prod_le_one' fun i _ => pow_le_one' (a i) _)
      (Finset.prod_le_pow_card _ _ _ fun i _ => (pow_le_pow_left' (b i) _).trans (pow_le_pow_right' h1 (c _)))
  refine (mul_le_mul' (mul_le_mul' p n) le_rfl).trans_eq ?_
  rw [one_mul, ← pow_mul, ← pow_mul, ← pow_add, show (Fintype.card σ + 1) * (l + 1) = (l + 1) * Fintype.card σ + l + 1 by ring, pow_succ h⁻¹, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ h0)]
end w803620.w382974
