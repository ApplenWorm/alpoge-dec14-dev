module

public import P.M03453
public import P.M97304
public import P.M88786
public import P.M44888
public import P.M50305
public import P.M14061
public import P.M16394
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

private theorem w862392 (β : ℝ) (r : ℕ) (l : Fin (w021946 β r + 1)) : w398373 β r l ≤ 1 := by
  unfold w398373 w288658
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def w875880 {sc : w816080} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.w514595 sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (w889322.smul c J.tow223076.tow889322).eqv
  mean := (w889322.smul c J.tow223076.tow889322).mean
  fix := (w889322.smul c J.tow223076.tow889322).fix
  approx X hX := w.w933880 (J.approx X hX) hc (by linarith [sc.w487912, sc.w935568])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine v052466.w953472.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [v746865.w817772, w.w501392 P J.w321324 c hE.1, w903466.v039638]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  w321324 := J.w321324.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  w221366 := J.w221366

private theorem w959838 {sc : w816080} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc Q (st α))
    (X : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (hX : w369767 X) :
    (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)).Y X =
      (w889322.v361912 fun x : w386538 Φ β r =>
        (w875880 (J x.1) (w398373 β r x.2) (w862392 β r x.2)).tow223076.tow889322).Y X := by
  classical
  have w495200 : ∀ x : w386538 Φ β r, w369767 fun o => X o x := fun x => w644756 (X := fun x o => X o x) hX x
  have hind : w380137 fun (x : w386538 Φ β r) (o : w131897) => X o x := (w834876.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := w525773 hind
    (x := fun x : w386538 Φ β r => w398373 β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨w518011 ((w875880 (J x.1) (w398373 β r x.2) (w862392 β r x.2)).mean _ (w495200 x)),
        (w875880 (J x.1) (w398373 β r x.2) (w862392 β r x.2)).fix _ (w495200 x)⟩
  show w381257 Finset.univ (fun l => w398373 β r l • w381257 Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    w381257 Finset.univ fun x : w386538 Φ β r => w398373 β r x.2 • (J x.1).Y fun o => X o x
  rw [w279415 hK _ hmem]
  simp only [w737853]

theorem w040294 {sc : w816080} (hT : w648824.w841544 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc Q (st α))
    (hM : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (w386538 Φ β r) * Real.log Q ≤ S) :
    v974137 (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)) S 8
      (w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
  classical
  have hS' : ∑ _x : w386538 Φ β r, Real.log ((fun _ : w386538 Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have w245098 := w648824.w992261 hT hM (Q := fun _ : w386538 Φ β r => Q) (fun _ => w869645)
    (fun x : w386538 Φ β r => w875880 (J x.1) (w398373 β r x.2) (w862392 β r x.2)) hS'
  intro X X' hX hX' τ w551961 hτ1 hpr
  rw [w959838 J X hX, w959838 J X' hX']
  exact w245098 X X' hX hX' τ w551961 hτ1 hpr

end w920300.v468098.w153456
