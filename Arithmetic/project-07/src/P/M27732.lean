module
public import P.M21290
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

local instance : Finset.HasAntidiagonal (ℕ × ℕ) where
  antidiagonal p := (Finset.antidiagonal p.1 ×ˢ Finset.antidiagonal p.2).map
    (Equiv.prodProdProdComm ℕ ℕ ℕ ℕ).toEmbedding
  mem_antidiagonal {p q} := by
    obtain ⟨⟨a, b⟩, c, d⟩ := q
    simp only [Finset.mem_map_equiv, Finset.mem_product, Finset.mem_antidiagonal]
    simp [Prod.ext_iff]

private theorem w107815 {x y : ℕ × ℕ → ℂ} {T S X Y : ℂ}
    (hx : HasSum (fun p ↦ x p * T ^ p.1 * S ^ p.2) X)
    (hy : HasSum (fun p ↦ y p * T ^ p.1 * S ^ p.2) Y) :
    HasSum (fun p ↦ (∑ q ∈ Finset.antidiagonal p, x q.1 * y q.2) * T ^ p.1 * S ^ p.2) (X * Y) := by
  set f : ℕ × ℕ → ℂ := fun p ↦ x p * T ^ p.1 * S ^ p.2 with hf
  set g : ℕ × ℕ → ℂ := fun p ↦ y p * T ^ p.1 * S ^ p.2 with hg
  have hfx : Summable fun p ↦ ‖f p‖ := summable_norm_iff.2 hx.summable
  have hfy : Summable fun p ↦ ‖g p‖ := summable_norm_iff.2 hy.summable
  have hfg : Summable fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ f z.1 * g z.2 :=
    summable_mul_of_summable_norm hfx hfy
  have hs : Summable fun p ↦ ∑ q ∈ Finset.antidiagonal p, f q.1 * g q.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hfg
  have ht : (∑' p, f p) * (∑' p, g p) = ∑' p, ∑ q ∈ Finset.antidiagonal p, f q.1 * g q.2 :=
    hx.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hy.summable hfg
  rw [hx.tsum_eq, hy.tsum_eq] at ht
  rw [ht]
  convert hs.hasSum using 2 with p
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [← Finset.mem_antidiagonal.1 hq]
  simp only [hf, hg, Prod.fst_add, Prod.snd_add, pow_add]
  ring

private theorem w956870 {ι : Type*} (I : Ideal A) {N a b : ℕ} {F : ι → ℍ → ℍ → ℂ}
    {c : ι → ℕ → ℕ → A} (hc : ∀ i m n, c i m n ∈ I)
    (hF : ∀ i, w038153 N a b (c i) (F i)) (t : Finset ι) :
    ∃ e : ℕ → ℕ → A, (∀ m n, e m n ∈ I ^ t.card) ∧
      w038153 N (t.card * a) (t.card * b) e fun τ σ ↦ ∏ i ∈ t, F i τ σ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun m n ↦ if (m, n) = (0, 0) then 1 else 0, fun m n ↦ by simp, fun τ σ ↦ ?_⟩
    convert hasSum_ite_eq ((0, 0) : ℕ × ℕ) (1 : ℂ) using 1
    · funext p
      split_ifs with hp <;> simp [hp]
    · simp
  | insert i t hi ih =>
    obtain ⟨e, he, hs⟩ := ih
    refine ⟨fun m n ↦ ∑ q ∈ Finset.antidiagonal (m, n), c i q.1.1 q.1.2 * e q.2.1 q.2.2,
      fun m n ↦ ?_, fun τ σ ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ']
      exact Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_mul (hc i _ _) (he _ _)
    · have h := w107815 (x := fun p ↦ algebraMap A ℂ (c i p.1 p.2))
        (y := fun p ↦ algebraMap A ℂ (e p.1 p.2)) (hF i τ σ) (hs τ σ)
      dsimp only
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
      convert h using 1
      · funext p
        simp only [map_sum, map_mul]
      · ring

theorem w038153.v508977 {ι : Type*} [Fintype ι] (I : Ideal A) {N a b : ℕ}
    {F : ι → ℍ → ℍ → ℂ} {c : ι → ℕ → ℕ → A} (hc : ∀ i m n, c i m n ∈ I)
    (hF : ∀ i, w038153 N a b (c i) (F i)) (k : ℕ) :
    ∃ e : ℕ → ℕ → A, (∀ m n, e m n ∈ I ^ k) ∧ w038153 N (k * a) (k * b) e
      fun τ σ ↦ (Finset.univ.val.map fun i ↦ F i τ σ).esymm k := by
  classical
  choose e he hs using w956870 I hc hF
  refine ⟨fun m n ↦ ∑ t ∈ Finset.univ.powersetCard k, e t m n, fun m n ↦ ?_, fun τ σ ↦ ?_⟩
  · refine Ideal.sum_mem _ fun t ht ↦ ?_
    rw [← (Finset.mem_powersetCard.1 ht).2]
    exact he t m n
  · have h := hasSum_sum (s := Finset.univ.powersetCard k) fun t _ ↦ hs t τ σ
    dsimp only
    rw [Finset.esymm_map_val, Finset.mul_sum]
    convert h using 1
    · funext p
      simp only [map_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_powersetCard.1 ht).2]

end ModularForm
