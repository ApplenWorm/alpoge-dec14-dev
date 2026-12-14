module
public import P.M87003
public import P.M47964
public import P.M03106
public import P.M32419

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w165149

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace v999155

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w115214 : w501510 sc.n D.w696289.b = D.w696289.w056814 * (D.w125775 + D.w117776) := by
  have w671926 : 0 ≤ D.w696289.w056814 := le_trans g.w751549.le D.w696289.w163821
  have hs : ∀ i, w604244 sc.n (D.w696289.b i) = D.w696289.w056814 * w604244 sc.n (D.w696289.a i) := by
    intro i
    simp only [w604244, w646399.b, NNReal.coe_mul, Real.coe_toNNReal _ w671926, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [w501510, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [w125775, w340011, w117776, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

theorem w583414 (B : w036615) (hB : B.Is fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o)) :
    w225675 (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hTop : B.top w.W = w851296 w.W (fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o)) := by
    rw [w851296, hB]
    rfl
  rw [hTop, w761826 hB.v807956]
  refine (w883580.w340130 hB.v807956).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.w024311, w.w024311]
  rcases Nat.eq_zero_or_pos (Fintype.card w743383) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < w340002 (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card w743383 := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.w696289.w868008.2
    have h2 := (D.w696289.w725041 (.inr ())).2
    have h3 : Real.log (Fintype.card w743383) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.w696289.w630560
    linarith

theorem w578267 (B : w036615) (hB : B.Is fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o)) :
    -(D.w125775 + D.w117776) - D.o / (g.β * sc.T ^ 2) ≤
      w530770 D.v932159 (w628217.w220534 (w035765 p.1.P) (w.w420401 p (B.v480196 w.W))) := by
  have hβ := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hA : g.β ≤ D.w696289.w056814 := D.w696289.w163821
  have w671926 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have w973029 : 0 < sc.T ^ 60 := by positivity
  have w532320 : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le w973029 hk
  have hneg := D.cur.neg B (D.w583414 B hB)
  have hip := (w.res p).w898439 D.cur.D D.cur.k D.w696289.w056814.toNNReal (B.v480196 w.W)
  rw [Real.coe_toNNReal _ w671926.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos w532320 w671926)]
  refine le_trans ?_ hneg
  rw [D.w115214]
  have w032394 : D.cur.err ≤ D.o * (D.cur.k * D.w696289.w056814) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have w687945 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.w595755
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left w687945 hb2.le
        have w911673 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.w696289.w056814) := by gcongr
  have w813904 : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.w696289.w056814) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right w032394 w813904.le
  have w694113 : (-(D.w125775 + D.w117776) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.w696289.w056814) =
      -(D.cur.k * (D.w696289.w056814 * (D.w125775 + D.w117776))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.w696289.w056814) := by
    ring
  rw [w694113]
  linarith

end v999155

end w883580.Field.v690086.w993584.w165149
