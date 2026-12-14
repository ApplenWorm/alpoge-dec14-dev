module

public import P.M50779
import P.M89427

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable (A : v746865)

open Classical in
def w163880 {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive w332342 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : w332342 ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      w332342 ι' (w373349 (w163880 e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      w332342 ι S a c (A.w752167 (w163880 e v) S + X)
        (y + a (e none) * (w322504.w553964 S - w322504.w553964 (w373349 (w163880 e v) S)) - Real.log (1 + c (e none)))

def w509441 {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * w322504.w553964 (U j) + Real.binEntropy (w322504.w553964 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem w699186 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    w167928.v265048 (w163880 e v) (w167928.w996387 e) (w167928.w252865 e v) (w167928.w737665 e) where
  w404988 := by
    ext j j'
    simp [Matrix.mul_apply, w167928.w996387, w163880, Matrix.one_apply]
  w061424 := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, w167928.w244853, w167928.w252865, w163880]
  w012600 := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, w167928.w996387, w167928.w244853, w167928.w252865, w167928.w737665, w163880, Matrix.one_apply]

private theorem w332342.unfold (h : A.w332342 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), w167928.w167986 S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, w167928.w167986.v509967 S a c⟩
  | step e v S a c X y w573381 _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, w167928.w167986.v189870 e (w699186 e v) w573381 h⟩

theorem w332342.w044907 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.v160903) (h : A.w332342 ι (w904492.w264436 U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.w509441 U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.w044907 hU

omit [Fintype ι] in
private theorem w815973 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * w223589 R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [w223589, hk.symm]) (by simp)]
  simp [w223589]

private theorem w500783 (e : ι ≃ κ) (S : A.M.Sub ι) : w322504.w553964 (v639631 e S) = w322504.w553964 S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      w322504.w553964 (v639631 e S) ≤ w322504.w553964 S := fun e S => by
    rw [w322504.w361357 (w223589 ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : v639631 e.symm (v639631 e S) = S := by
    classical
    have one : w223589 ℚ e.symm * w223589 ℚ e = 1 := by
      rw [w815973]
      ext i j
      simp [w223589, Matrix.one_apply, eq_comm]
    rw [v639631, v639631, w167928.v708928, one, w167928.v117787]
  simpa only [back] using le e.symm (v639631 e S)

theorem w332342.v639631 (h : A.w332342 ι S a c X y) (e : ι ≃ κ) :
    A.w332342 κ (v639631 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact w332342.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y w573381 h _ =>
    have w102701 : w373349 (w163880 (p.trans e) v) (v746865.v639631 e S) = w373349 (w163880 p v) S := by
      rw [w373349, v746865.v639631, w167928.v708928, w815973]
      congr 1
      ext j k
      simp [w163880]
    have w240723 : A.w752167 (w163880 (p.trans e) v) (v746865.v639631 e S) = A.w752167 (w163880 p v) S :=
      tsum_congr fun ℓ => congrArg _ (w018713 ℓ e (Equiv.refl ι') (w163880 p v) S)
    have := w332342.step (p.trans e) v (v746865.v639631 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using w573381) (by simpa [w102701] using h)
    simpa [w102701, w240723, w500783] using this

theorem w332342.shift (h : A.w332342 ι S a c X y) (α : ℝ) :
    A.w332342 ι S (fun j => a j + α) c X (y + α * w322504.w553964 S) := by
  induction h with
  | nil ι S a c =>
    rw [w167928.w373873 S ⊥, w322504.w629957, mul_zero, add_zero]
    exact w332342.nil ι _ _ _
  | step e v S a c X y w573381 _ ih =>
    have := w332342.step e v S (fun j => a j + α) c X _ (by simpa using w573381) ih
    convert this using 1
    ring

private theorem w877953 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem w332342.v655071 (h : A.w332342 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.w332342 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, w332342.nil ι _ _ _⟩
  | step e v S a c X y w573381 _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, w332342.step e v S a (fun j => c j + c' j) X y' w573381 (by simpa only [add_right_comm] using h)⟩
    have := w877953 (c (e none)) (c' (e none))
    rw [w167928.w511748 e]
    linarith

end v746865
end w357961
