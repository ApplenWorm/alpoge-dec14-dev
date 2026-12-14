module
public import P.M87003
public import P.M47964
public import P.M56492
public import P.M49035
public import P.M91876
public import P.M34458
public import P.M25131
public import P.M74183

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

theorem w692458 {A : w131897 → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : v780494 A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [v780494, hA, hr]

theorem w963358 {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (w778835 D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem w618557 {K A e β T G D1 dg w962180 ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (w169087 : K * G - 2 * e ≤ ci) (w375690 : dg ≤ K * D1 + e) (hnr : 3 * w962180 ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * w962180) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have w671926 : 0 < A := lt_of_lt_of_le hβ hA
  have w973029 : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le w973029 hK
  have hKA : 0 < K * A := mul_pos hK0 w671926
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * w962180 := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have w619423 : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have w911673 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 w619423
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * w962180) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section w065918

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

theorem w584209 (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (hA : 0 ≤ w696289.w056814) (i) :
    w604244 sc.n (w696289.b i) = w696289.w056814 * w604244 sc.n (w696289.a i) := by
  simp only [w604244, w646399.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem w288670 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ w604244 n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem w652329 (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) {lo hi t : ℝ} (w054873 : w696289.w875043 lo hi)
    (ht : hi ≤ t) :
    w696289.w915440 t ∅ = t * ∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) + w696289.D₁ := by
  unfold w646399.w915440 w646399.D₁ w217650
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) =
      (w696289.w056814.toNNReal : ℝ) * ((w696289.a (none, w696289.τ) m μ : ℝ) - w696289.a (some (.inr w696289.j), w696289.τ) m μ) := by
    simp only [w646399.b, NNReal.coe_mul]; ring
  by_cases hd : (w696289.a (none, w696289.τ) m μ : ℝ) - w696289.a (some (.inr w696289.j), w696289.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have w159613 : min t μ = μ := min_eq_right ((w054873 m μ hd).2.trans ht)
    simp only [w159613]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end w065918

namespace v999155

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w250419 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • w851296 w.W Z) ≤ 3) :
    dist (t • w851296 (w.A.res p.1.P) Z) ((w.res p).w420401 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← w883580.Field.v690086.w993584.w405871 w.tov166225 p w512847]
  change dist (t • (w.res p).w420401 (w851296 w.W Z)) _ ≤ 3
  rw [← (w.res p).w817772 t, dist_comm]
  exact (w883580.Field.v166225.w586893 w.tov166225 p y _).trans hy

theorem w622993 : D.v932159 = (w.res p).w473205 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal := rfl

theorem w094793 : 3 * w225675 ((w.res p).w637387 D.cur.D.v565840) ≤ D.cur.err := by
  rw [(w.res p).w596685 D.cur.D.v565840 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.w658930

theorem w553714 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem w204126 :
    ∑ τ', w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) = D.w696289.w056814 * D.w117776 := by
  have hA : 0 ≤ D.w696289.w056814 := g.w751549.le.trans D.w696289.w163821
  simp only [w584209 D.w696289 hA, v999155.w117776, Finset.mul_sum]

theorem w946472 (t : ℝ≥0) (w038255 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.w117776 - D.o ≤ w628217.v748064 OnePoint.infty (t • D.w664428 D.Y) D.v932159 - D.v932159.v201174 := by
  have hβ : 0 < g.β := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w671926 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ D.w696289.w163821
  have w833424 : (1 : ℝ) ≤ t := by exact_mod_cast w038255
  have hY : w369767 D.Y := D.w696289.w154405 (.inr ())
  obtain ⟨y, hyI, w590547, hyg⟩ := D.cur.w899619 (t : ℝ) w833424 ht' (w778835 w.D (w340002 (.inr ())))
    (w963358 w404670.le (D.w696289.w725041 (.inr ())).2) D.Y hY (fun x => w136914 (w.v072991 1) x)
    (w692458 (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have w557112 : (tov129527 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [tov129527, Matrix.det_fin_two]
  have hF : toF (tov129527 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = w004295 (OnePoint.infty : OnePoint L) := by
    rw [w075128]; ext i j; fin_cases i <;> fin_cases j <;> simp [tov129527, toF]
  have hgx : (tov129527 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      w004295 (OnePoint.infty : OnePoint (w637941 p.1.P)) := by
    rw [w075128]; ext i j; fin_cases i <;> fin_cases j <;> simp [tov129527]
  have hc := (w.res p).w438770 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal w557112 hgx hyI
    (w250419 hY.1 t y w590547)
  rw [hF, Real.coe_toNNReal _ w671926.le] at hc
  rw [w622993]
  have hG : D.w696289.w056814 * (t * D.w117776) + D.w696289.D₁ ≤ D.w696289.w915440 t ∅ := by
    rw [w652329 D.w696289 D.w247121 ht, D.w204126]; exact le_of_eq (by ring)
  unfold v999155.o
  exact w618557 hβ (by linarith) D.w553714 D.w696289.w163821 D.cur.w595755 hyg D.cur.w350803 D.w094793 hG hc

theorem w532773 (t : ℝ≥0) (w038255 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (t • D.w664428 D.w696289.X) D.v932159 - D.v932159.v201174 := by
  have hβ : 0 < g.β := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w671926 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ D.w696289.w163821
  have w833424 : (1 : ℝ) ≤ t := by exact_mod_cast w038255
  have hX : w369767 D.w696289.X := w357961.w080701.w063112.w812984 (E := D.w696289.X) (E' := fun o => (D.w696289.T₀ o, D.w696289.T₁ o)) D.w696289.w405995
  have hu : ∀ v, D.w696289.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.w802241 v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, w590547, hyg⟩ := D.cur.w685399 0 hu hh (t : ℝ) w833424 ht' (w778835 w.D N)
    (w963358 w404670.le D.w696289.w868008.2) D.w696289.X hX (fun x => w136914 (w.v072991 1) x)
    (w692458 (fun o h => h (by simp [w646399.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have w557112 : (w025540 (D.w696289.τ • (0 : 𝓞 L))).det = 1 := by simp [w025540, Matrix.det_fin_two_of]
  have hgx : (w025540 (D.w696289.τ • (0 : 𝓞 L))).map p.1.ι =
      w004295 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, w004295]
  have hc := (w.res p).w438770 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal w557112 hgx hyI
    (w250419 hX.1 t y w590547)
  rw [Real.coe_toNNReal _ w671926.le] at hc
  rw [w622993]
  have hG : D.w696289.w056814 * 0 + D.w696289.D₁ ≤ D.w696289.w915440 t ∅ := by
    rw [w652329 D.w696289 D.w247121 ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => w288670 _ _))
  have h := w618557 hβ (by linarith) D.w553714 D.w696289.w163821 D.cur.w595755 hyg D.cur.w350803 D.w094793 hG hc
  unfold v999155.o
  linarith

end v999155

end w883580.Field.v690086.w993584.w165149
