module

public import P.M58629
public import P.M24752
public import P.M23301
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w710012

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w697782 {w : w883580.w178017} {sc : w816080} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : w561867 Pl w776805 σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ) (V : w131897 → Box Q) (hV : w369767 V) :
    |w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y V) ^ 2 - w249205 sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : w131897 → Box Q := fun o => e.w381272 u (V o) with hX
  have w815779 : w369767 X := v477383.w723595 (e.w259327 u) V hV
  have hpi := w834876.mp (show w369767 fun ω α => (fun α ω => X ω α) α ω from w815779)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).v463997 = 0 ∧ v050344 (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := w154686 hpi.2 hc hc
  have hY : (w479061 e (fun α => (J α).tow223076.tow889322) u).Y V =
      w381257 Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, w249205, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |w225675 ((J α).Y (fun o => X o α)) ^ 2 - w081091 sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).w099495 w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end w920300.v307400.w710012
