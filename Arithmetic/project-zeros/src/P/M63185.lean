module

public import P.M24752
public import P.M23836
public import P.M30227
public import P.M38826
public import P.M61922
public import P.M01786
public import P.M07095
public import P.M48199
public import P.M24400
public import P.M33631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w686663

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem w137585 {sc : w816080} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (q α) (a α)) {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.w953472 (1 / 8) fun P =>
      ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) →
        (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 (X α)) ω) ≤ sc.τ) →
        dist (w.A.w420401 P (w.v377735 J X)) (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with w204067
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have he : 0 < sc.e := sc.w126749
  have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
  have he1 : sc.e ≤ 1 / 100 := w251178.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans w743664
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine v052466.w953472.mono sc.ω (v052466.w064037 sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have w719483 : w.v377735 J X = 0 := by
      unfold w178017.v377735 w381257
      simp [Finset.univ_eq_empty]
    have w819175 : (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α)) = 0 := by
      unfold w381257
      simp [Finset.univ_eq_empty]
    have w595136 : (N : ℝ) = 0 := by simp [w204067, Fintype.card_eq_zero]
    rw [w719483, w819175, w595136]
    have h1 : dist (w.A.w420401 P 0) 0 = w225675 (w.A.w420401 P 0) := rfl
    have h2 : w225675 (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, v746865.w466093, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have w842823 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left w251178 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have w729139 : 10 * (N : ℝ) ≤ sc.G := hN.trans w743664
  have w111153 : ∀ α, w369767 (X α) := w644756 hX
  obtain ⟨-, hcomm⟩ := w.w250156 Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (w111153 α)) (fun α _ => (J α).approx _ (w111153 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (w071776 hG he he1 hN1 w729139 sc.w659948)
  simp only [one_smul] at hcomm
  have w599502 : sc.ω.w953472 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 (X α)) →
        dist (w.A.w420401 P ((J α).Y (X α))) (w.v439092 P sc.n (a α) E) ≤ sc.e :=
    v052466.w600634 sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 (X α)) →
        dist (w.A.w420401 P ((J α).Y (X α))) (w.v439092 P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (w111153 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w204067] at w599502
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w599502 hcomm) (by linarith) ?_
  rintro P - ⟨w773064, hPc⟩ E w904687 w748464
  set C := w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α) with w328731
  set w661631 := w381257 Finset.univ fun α => w.A.w420401 P ((J α).Y (X α)) with w139107
  have w784561 : dist C w661631 ≤ N * sc.e := by
    have h1 := w920300.w568902.w196889 Finset.univ
      (fun α => w.v439092 P sc.n (a α) (E α)) (fun α => w.A.w420401 P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.v439092 P sc.n (a α) (E α)) (w.A.w420401 P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact w773064 α hα (E α) ⟨w644756 w904687 α, w748464 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w204067] at h2
    linarith only [h1, h2]
  have w467552 : dist w661631 (w.A.w420401 P (w.v377735 J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.w420401 P (w.v377735 J X)) w661631 C
  rw [dist_comm (w.A.w420401 P (w.v377735 J X)) w661631, dist_comm w661631 C] at t
  linarith only [t, w784561, w467552, w842823, he]

end w920300.v476208.w686663
