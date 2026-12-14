module
public import P.M35475
public import P.M62835

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K]

private theorem w446737 (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem w450239 : w009082 := by
  intro K _ _ n α l
  exact w273704 _ _ (fun w => w446737 (fun y => w y) α l)
    (fun v => w446737 (fun y => v y) α l)

end w439130.v447140.v804606
