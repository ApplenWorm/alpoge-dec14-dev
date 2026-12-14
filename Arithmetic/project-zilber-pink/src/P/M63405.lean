module
public import P.M12837
public import P.M68806

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem w165323 (hW : w356041) (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : w584984 p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : w849085 n b) :
    v376252 p n b C = v376252 p n b (w514563 n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (w781501 n U A C q.1 q.2 : ℝ) * v376252 p n b (w398937 q.1 (w868153 (U q.2))) := by
  have w743437 : MeasurableSet (v383305 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := w060847 (A := A) (C := C) (n := n) hU
  have hφ := w191251 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold v376252
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, w954584⟩ := v893965.w190036 w743437 hb j
  obtain ⟨hP, hPb⟩ := v893965.w190036 w743437 hφ j
  have e := v893965.w335303 (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => w781501 n U A C q.1 q.2) hH w954584 hP hPb
    (g := fun q => w883580.v036057 p (w398937 q.1 (w868153 (U q.2)) j))
    (fun q _ => (v893965.w190036 w743437 (w383446 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (v893965.w190036 w743437 (w383446 (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans w025060 p (w883580.v036057 p (b j)) (w883580.v036057 p (w514563 n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, w781501 n U A C q.1 q.2 • w883580.v036057 p (w398937 q.1 (w868153 (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w883580.v036057]
    by_cases hμ : μ ∈ v383305 p
    · simp only [Set.indicator_of_mem hμ]
      rw [← w631372 hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold w098111 w626881
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [w398937]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end w883580.Cone.w307353
