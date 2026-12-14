module
public import P.M71440
public import P.M88786
public import P.M00916
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w066288

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v599355

theorem w765001 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w283755 {w : w178017} {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → w889322 w Γ} {S Λ e : ℝ}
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
  refine (w765001 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * w001460 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * w001460 τ S := by simp; ring

theorem w584478 {w : w178017} {sc : w816080} (hT : w648824.w841544 sc) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : ℕ} [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc Q (a α)) {S : ℝ}
    (hS : Fintype.card σ * Real.log Q ≤ S) :
    v974137 (w255945 r (w889322.v361912 fun α => (J α).tow223076.tow889322)) S (8 * ((r : ℝ) + 1) * r)
      (((r : ℝ) + 1) * r * (w648824.v670591 sc 1 * Real.sqrt (Fintype.card σ))) := by
  set E : ℝ := w648824.v670591 sc 1 * Real.sqrt (Fintype.card σ) with hE
  have w076856 : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by linarith [sc.w487912]) _) (Real.sqrt_nonneg _)
  have hS' : ∑ _α : σ, Real.log Q ≤ S := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hS
  have hy : v974137 (w889322.v361912 fun α => (J α).tow223076.tow889322) S 8 E :=
    w648824.w992261 (Q := fun _ => Q) hT hσ (fun _ => hQ) J hS'
  have w908846 : ∀ l : Fin (r + 1),
      v974137 (w889322.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) S (8 * r) (r * E) := by
    intro l
    have hc : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]; exact_mod_cast Nat.sub_le r l
    have hc0 : (0 : ℝ) ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    refine w132258 (w171939 _ hy) ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_right hc w076856
  have hpi := w283755 w908846
  have w734129 := w892367 (v477383.w546029 (w223430 σ r Q)) hpi
  refine w132258 w734129 (le_of_eq ?_) (le_of_eq ?_) <;> push_cast <;> ring

end w920300.v599355.w066288
