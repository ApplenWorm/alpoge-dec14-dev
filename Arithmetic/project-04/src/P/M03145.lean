import P.M19671
import P.M21755
set_option autoImplicit false
namespace w258468.w949994
open Set

theorem w161048 {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : w803620.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem w853816 : w258468.w273120 := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := w132868 (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have w747348 := (w161048 (b := ξ) (O := O)).1 le_rfl
  have w583709 := (w161048 (b := y) (O := O)).1 le_rfl
  exact le_antisymm (w161048.2 ⟨w583709.1, a3 O hO _ w583709.1 w583709.2⟩) (w161048.2 ⟨w747348.1, fun j => w433986 O hO w747348.2 (a2 j)⟩)

end w258468.w949994
