module

public import P.M23067
public import P.M05730

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w400859.w969117

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w735197 {σ : Type} [Fintype σ] {J : σ → Finset v642603}
    (w513829 : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, w964890 (J i) (x i) ∧ (x i).v463997 = 0) (hx' : ∀ i, w964890 (J i) (x' i) ∧ (x' i).v463997 = 0) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := w883580.w540918 J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => w513829 hac)
  rw [← Finset.sum_map_toList]
  exact h

end w920300.w400859.w969117
