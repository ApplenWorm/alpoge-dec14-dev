import P.M06805

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w291274 (φ : K) (m : ℕ) (f : K) : f ∈ w146028 k φ m ↔
    IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simpa using ⟨isIntegral_zero, isIntegral_zero⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, add_div x y _ ▸ hx.2.add hy.2⟩
  | smul a x _ hx =>
    have h (ψ : K) : IsIntegral (Algebra.adjoin k {ψ}) (algebraMap k K a) :=
      isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k {ψ}) a)
    rw [Algebra.smul_def, mul_div_assoc]
    exact ⟨(h _).mul hx.1, (h _).mul hx.2⟩

theorem w019157 {φ c : K} (hφ : φ ≠ 0) (hc : c ∈ Algebra.adjoin k {φ}) :
    ∀ᶠ m in atTop, c * φ⁻¹ ^ m ∈ Algebra.adjoin k {φ⁻¹} := by
  have h1 (m : ℕ) : φ⁻¹ ^ m ∈ Algebra.adjoin k {φ⁻¹} := pow_mem (Algebra.self_mem_adjoin_singleton k _) m
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Set.mem_singleton_iff.1 hx, pow_add, pow_one, mul_inv_cancel_left₀ hφ]
    exact h1 m
  | algebraMap a => exact .of_forall fun m => mul_mem (algebraMap_mem _ a) (h1 m)
  | add x y _ _ hx hy => filter_upwards [hx, hy] with m hx hy using add_mul x y _ ▸ add_mem hx hy
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx.exists
    obtain ⟨b, hb⟩ := hy.exists
    filter_upwards [eventually_ge_atTop (a + b)] with m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    convert mul_mem (mul_mem ha hb) (h1 m) using 1
    ring

theorem w964740 {φ f : K} (hφ : φ ≠ 0) (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    ∀ᶠ m in atTop, f ∈ w146028 k φ m := by
  obtain ⟨p, hp, hpf⟩ := id hf
  have h := (eventually_all_finset (Finset.range p.natDegree)).2 fun i _ =>
    w019157 hφ (p.coeff i).2
  filter_upwards [h] with m hm
  refine (w291274 φ m f).2 ⟨hf, ?_⟩
  set q := p.map (algebraMap _ K) with hq
  have hqm : (q.scaleRoots (φ⁻¹ ^ m)).Monic := (Polynomial.monic_scaleRoots_iff _).2 (hp.map _)
  have hl : q.scaleRoots (φ⁻¹ ^ m) ∈ Polynomial.lifts (algebraMap (Algebra.adjoin k {φ⁻¹}) K) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ?_
    suffices h : (q.scaleRoots (φ⁻¹ ^ m)).coeff i ∈ Algebra.adjoin k {φ⁻¹} from ⟨⟨_, h⟩, rfl⟩
    rw [Polynomial.coeff_scaleRoots, hq, hp.natDegree_map, Polynomial.coeff_map]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi
      rw [show p.natDegree - i = d + 1 by omega, pow_succ', ← mul_assoc]
      exact mul_mem (hm i (Finset.mem_range.2 hi)) (pow_mem (pow_mem (Algebra.self_mem_adjoin_singleton k _) _) _)
    · simp [hp.coeff_natDegree]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hqm
  refine ⟨r, hrm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hr, div_eq_inv_mul, ← inv_pow]
  exact Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (r := f) (by rwa [hq, Polynomial.eval₂_map])

end w439130.w705092.Field
