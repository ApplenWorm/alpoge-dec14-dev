module
public import P.M97185
public import P.M40657
public import P.M16698
public import P.M93060
public import P.M56492

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)

theorem w401950 {Γ : Type} (Z : w131897 → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • w851296 w.W Z) ≤ 3) :
    dist (t • D.w664428 Z) (S.res.w420401 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.w420401 (w851296 w.W Z)) _ ≤ 3
  rw [← S.res.w817772 t, dist_comm]
  exact (S.res.w429674 _ _).trans hy

theorem w054471 : D.v932159 = S.res.w473205 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal := rfl

theorem w275825 : 3 * w225675 (S.res.w637387 D.cur.D.v565840) ≤ D.cur.err := by
  rw [S.res.w596685 D.cur.D.v565840 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.w658930

theorem w040643 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem w445968 :
    ∑ τ', w604244 sc.n (D.w696289.b (some (.inr D.w696289.j), τ')) = D.w696289.w056814 * D.w117776 := by
  have hA : 0 ≤ D.w696289.w056814 := g.w751549.le.trans D.w696289.w163821
  simp only [w883580.Field.v690086.w993584.w165149.w584209 D.w696289 hA, w196957.w117776, Finset.mul_sum]

theorem w873399 (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.w696289.w056814 * (t * D.w117776) + D.w696289.D₁ ≤ D.w696289.w915440 t ∅ := by
  rw [w883580.Field.v690086.w993584.w165149.w652329 D.w696289 D.w247121 ht, D.w445968]
  exact le_of_eq (by ring)

variable {D}

theorem w946472 (t : ℝ≥0) (w038255 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.w117776 - D.o ≤ w628217.v748064 OnePoint.infty (t • D.w664428 D.Y) D.v932159 - D.v932159.v201174 := by
  have hβ : 0 < g.β := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w671926 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ D.w696289.w163821
  have w833424 : (1 : ℝ) ≤ t := by exact_mod_cast w038255
  have hY : w369767 D.Y := D.w696289.w154405 (.inr ())
  obtain ⟨y, hyI, w590547, hyg⟩ := D.cur.w899619 (t : ℝ) w833424 ht' (w778835 w.D (w340002 (.inr ())))
    (w883580.Field.v690086.w993584.w165149.w963358 w404670.le (D.w696289.w725041 (.inr ())).2) D.Y hY
    (fun x => w136914 (w.v072991 1) x)
    (w883580.Field.v690086.w993584.w165149.w692458 (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have w557112 : (tov129527 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [tov129527, Matrix.det_fin_two]
  have hF : toF (tov129527 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      w004295 (OnePoint.infty : OnePoint L) := by
    rw [w075128]; ext i j; fin_cases i <;> fin_cases j <;> simp [tov129527, toF]
  have hgx : (tov129527 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      w004295 (OnePoint.infty : OnePoint (w637941 p.1.P)) := by
    rw [w075128]; ext i j; fin_cases i <;> fin_cases j <;> simp [tov129527]
  have hc := S.res.w438770 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal w557112 hgx hyI
    (D.w401950 D.Y t y w590547)
  rw [hF, Real.coe_toNNReal _ w671926.le] at hc
  rw [w054471]
  unfold w196957.o
  exact w883580.Field.v690086.w993584.w165149.w618557 hβ (by linarith) D.w040643 D.w696289.w163821 D.cur.w595755 hyg
    D.cur.w350803 D.w275825 (D.w873399 t ht) hc

theorem w532773 (t : ℝ≥0) (w038255 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.w117776 - D.o ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (t • D.w664428 D.w696289.X) D.v932159 - D.v932159.v201174 := by
  have hβ : 0 < g.β := g.w751549
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w671926 : 0 < D.w696289.w056814 := lt_of_lt_of_le hβ D.w696289.w163821
  have w833424 : (1 : ℝ) ≤ t := by exact_mod_cast w038255
  have hX : w369767 D.w696289.X := w357961.w080701.w063112.w812984 (E := D.w696289.X)
    (E' := fun o => (D.w696289.T₀ o, D.w696289.T₁ o)) D.w696289.w405995
  have hu : ∀ v, D.w696289.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.w802241 v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, w590547, hyg⟩ := D.cur.w685399 0 hu hh (t : ℝ) w833424 ht' (w778835 w.D N)
    (w883580.Field.v690086.w993584.w165149.w963358 w404670.le D.w696289.w868008.2) D.w696289.X hX (fun x => w136914 (w.v072991 1) x)
    (w883580.Field.v690086.w993584.w165149.w692458 (fun o h => h (by simp [w646399.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have w557112 : (w025540 (D.w696289.τ • (0 : 𝓞 L))).det = 1 := by simp [w025540, Matrix.det_fin_two_of]
  have hgx : (w025540 (D.w696289.τ • (0 : 𝓞 L))).map p.1.ι =
      w004295 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, w004295]
  have hc := S.res.w438770 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal w557112 hgx hyI
    (D.w401950 D.w696289.X t y w590547)
  rw [Real.coe_toNNReal _ w671926.le] at hc
  rw [w054471]
  unfold w196957.o
  exact w883580.Field.v690086.w993584.w165149.w618557 hβ (by linarith) D.w040643 D.w696289.w163821 D.cur.w595755 hyg
    D.cur.w350803 D.w275825 (D.w873399 t ht) hc

end w196957

end w920300.v705012
