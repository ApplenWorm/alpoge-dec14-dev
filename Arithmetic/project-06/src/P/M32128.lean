module
public import P.M10997
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem w747391.v508977 {ι : Type*} [Fintype ι] (I : Ideal A) {N b : ℕ}
    {F : ι → ℍ → ℂ} {c : ι → ℕ → A} (hc : ∀ i n, c i n ∈ I)
    (hF : ∀ i, w747391 N b (c i) (F i)) (k : ℕ) :
    ∃ e : ℕ → A, (∀ n, e n ∈ I ^ k) ∧
      w747391 N (k * b) e fun τ ↦ (Finset.univ.val.map fun i ↦ F i τ).esymm k := by
  classical
  choose e he hs using fun t : Finset ι ↦
    w747391.v761678 I t (fun i _ n ↦ hc i n) (fun i _ ↦ hF i)
  refine ⟨fun n ↦ ∑ t ∈ Finset.univ.powersetCard k, e t n, fun n ↦ ?_, fun τ ↦ ?_⟩
  · refine Ideal.sum_mem _ fun t ht ↦ ?_
    rw [← (Finset.mem_powersetCard.1 ht).2]
    exact he t n
  · have h := hasSum_sum (s := Finset.univ.powersetCard k) fun t _ ↦ hs t τ
    dsimp only
    rw [Finset.esymm_map_val, Finset.mul_sum]
    convert h using 1
    · funext n
      simp only [map_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_powersetCard.1 ht).2]

end ModularForm
