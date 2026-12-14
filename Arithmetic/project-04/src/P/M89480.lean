import P.M32806
import P.M89957

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
open w848704 (w687479)
def w277387 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => v775441 k K → v810589 F j → ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (z : σ → K) D (x : ι → K) m c g, v021549 k K →
  w387038 (k := F) (j ∘ z) D → w161820 D m (fun O => ht (j ∘ x) O ^ c) g → g ∈ span F (range j)
def w485410 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => v021549 k K → v021549 k F → v775441 k K → v810589 F j → ∀ (τ σ : Type) [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
  (w848696 : ValuationSubring F) (u : τ → F) i (z : σ → K), w220459 k w848696 u i → w369767 w848696 (u i) → IsTranscendenceBasis k z → ∃ O : ValuationSubring L, O.comap (algebraMap F L) = w848696 ∧
    w220459 k O (Sum.elim (algebraMap F L ∘ u) (j ∘ z)) (.inl i) ∧ w369767 O (algebraMap F L (u i)) ∧
    ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = w874281 O (algebraMap F L ∘ a)
def w531804 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => ∀ [Algebra w687479 k], v021549 w687479 k → v021549 k F → v775441 k F → v021549 k K → v775441 k K → v810589 F j →
  ∀ W : IntermediateField F L, w909576 F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def w590251 : Prop := w846000 → w999701 → w931621 → w243048 → w357598 → w896348 → w383877 → w277387 → w485410 → w459012 → w531804
def w854589 : Prop := w170348 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → v021549 k K → v810589 F j → ∀ W : IntermediateField F L, w909576 F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def w991236 : Prop := w357598 → w825979 → w531804 → w854589
def w492672 : Prop := w046856 fun k K _ _ _ => IsAlgClosed k → v021549 k K → ∃ V : Submodule k K, V.FG ∧ ∀ W : IntermediateField k K, w909576 k W →
  ∃ E ≤ V, W = adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}
def w068642 : Prop := w846000 → w383877 → v893965.v992012 → w492672
def w712246 : Prop := w456900 → w357598 → w128749 → w492672 → w854589 → w978068
def w215895 : Prop := w046856 fun k W _ _ _ => IsAlgClosed k → w909576 k W → Finite (W ≃ₐ[k] W)
def w353092 : Prop := w846000 → w456900 → w357598 → w226204 → w942037 → w215895
def w123733 : Prop := w456900 → w978068 → w215895 → v006515
theorem w599363 (w676138 : w846000) (w824676 : w999701) (w840570 : w931621) (rel : w243048) (sub : w456900) (w401430 : w357598) (pow : w896348) (fin : w383877) (w807418 : w825979) (vec : w226204) (w059037 : w459012) (w002935 : w128749) (w761743 : w942037) (b : v893965.v992012)
    (den : w277387) (w500014 : w485410) (w575353 : w590251) (r : w991236) (w678970 : w068642) (w136255 : w712246) (w817982 : w353092) (map : w123733) : w978068 ∧ v006515 :=
  have s := w136255 sub w401430 w002935 (w678970 w676138 fin b) (r w401430 w807418 (w575353 w676138 w824676 w840570 rel w401430 pow fin den w500014 w059037))
  ⟨s, map sub s (w817982 w676138 sub w401430 vec w761743)⟩
end w803620
