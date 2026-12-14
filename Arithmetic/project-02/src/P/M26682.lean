module
public import Mathlib

@[expose] public section

noncomputable section
namespace w439130.w056610.w752253

private lemma w082055 {K ι n : Type} [Field K] [Fintype ι] [Fintype n] [DecidableEq n]
    (Y : ι → n → K) (C : n → ι → K) :
    (Matrix.of fun i j => ∑ l, C i l * Y l j).det =
      ∑ σ : n → ι, (∏ i, C i (σ i)) * (Matrix.of fun i j => Y (σ i) j).det := by
  have h : (Matrix.of fun i j => ∑ l, C i l * Y l j) = fun i => ∑ l, C i l • Y l := by
    ext i j
    simp [Finset.sum_apply]
  classical
  rw [h]
  change Matrix.detRowAlternating.toMultilinearMap _ = ∑ σ : n → ι, (∏ i, C i (σ i)) *
    Matrix.detRowAlternating.toMultilinearMap fun i => Y (σ i)
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]

theorem w353496 {K ι n : Type} [Field K] [Fintype ι] [Fintype n]
    [DecidableEq n] (O : ValuationSubring K) (Y : ι → n → K) (σ₀ : n → ι)
    (w645331 : ∀ σ : n → ι, O.valuation (Matrix.of fun i j => Y (σ i) j).det ≤
      O.valuation (Matrix.of fun i j => Y (σ₀ i) j).det)
    (h₀ : (Matrix.of fun i j => Y (σ₀ i) j).det ≠ 0) (C : n → ι → K)
    (hC : ∀ i l, C i l ∈ O) :
    (Matrix.of fun i j => ∑ l, C i l * Y l j).det /
      (Matrix.of fun i j => Y (σ₀ i) j).det ∈ O := by
  rw [w082055, Finset.sum_div]
  refine O.sum_mem fun σ _ => ?_
  rw [mul_div_assoc]
  refine mul_mem (O.prod_mem fun i _ => hC i (σ i)) ?_
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using h₀)]
  exact w645331 σ

end w439130.w056610.w752253
