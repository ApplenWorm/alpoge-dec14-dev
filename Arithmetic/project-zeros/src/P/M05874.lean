module
public import P.M00916
public import P.M33631
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w283755 {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → w889322 w Γ} {S Λ e : ℝ}
    (h : ∀ l, v974137 (F l) S Λ e) : v974137 (w889322.v361912 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ w551961 hτ1 hpr
  have w168011 : ∀ l, w369767 fun o => X o l := fun l =>
    ((w834876 (E := fun l o => X o l)).mp hX).1 l
  have w808124 : ∀ l, w369767 fun o => X' o l := fun l =>
    ((w834876 (E := fun l o => X' o l)).mp hX').1 l
  have w483530 : ∀ l, v780494 (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * w001460 τ S :=
    fun l => h l _ _ (w168011 l) (w808124 l) τ w551961 hτ1 (w483530 l)
  show dist (w889322.w467756 F X) (w889322.w467756 F X') ≤ N * e + N * Λ * w001460 τ S
  unfold w889322.w467756
  refine (w568902.w196889 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * w001460 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * w001460 τ S := by simp; ring

end w920300.v468098.w211720
