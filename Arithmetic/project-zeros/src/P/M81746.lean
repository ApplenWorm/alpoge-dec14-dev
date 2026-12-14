module
public import P.M57794
public import P.M54655

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w677417 {k : ℕ} (z : Fin k → h.W.M.F) (hz : ∀ v, h.w152852 (z v)) (R : ℕ) (hR : ∀ v, w904492.w327685 (z v) R) :
    h.w445346 (v515891 h z R) = -∑ v, h.v319926 (z v) := by
  have hw : ∀ p : Fin k × Fin (2 * R), h.W.v968609 ((z p.1).step ((R : ℝ) - ((p.2 : ℕ) : ℝ))) :=
    fun p => (hz p.1).2 _
  rw [v515891, h.toExt.w488049 _ hw, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w569962.w464840 (hz v) (hR v), neg_neg]
  rw [Fin.sum_univ_eq_sum_range (fun i => h.w445346 ((z v).step ((R : ℝ) - (i : ℝ)))) (2 * R)]
  symm
  refine Finset.sum_nbij' (fun j : ℤ => ((R : ℤ) - j).toNat) (fun i : ℕ => (R : ℤ) - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    have e : ((((R : ℤ) - j).toNat : ℕ) : ℝ) = (R : ℝ) - (j : ℝ) := by
      rw [show ((((R : ℤ) - j).toNat : ℕ) : ℝ) = ((((R : ℤ) - j).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    simp only [e, sub_sub_cancel]

end w920300.v493898.w704916
