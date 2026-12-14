module

public import P.M50779
import P.M89427
import P.M17767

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
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      w332342 ι' (w373349 (w163880 e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      w332342 ι S a c (A.w752167 (w163880 e v) S + X)
        (y + a (e none) * (w322504.w553964 S - w322504.w553964 (w373349 (w163880 e v) S)) - Real.log (1 + c (e none)))

def w509441 {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * w322504.w553964 (U j) + Real.binEntropy (w322504.w553964 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem w699186 [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    w167928.v265048 (w163880 e v) (w167928.w996387 e) (w167928.w252865 e v) (w167928.w737665 e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, w163880, w167928.w996387, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, w163880, w167928.w244853, w167928.w252865, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, w163880, w167928.w996387, w167928.w244853, w167928.w252865, w167928.w737665,
        Matrix.one_apply]

private theorem w332342.unfold (h : A.w332342 ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      w167928.w167986 S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, w167928.w167986.v509967 S a c⟩
  | step e v S a c X y w573381 _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, w167928.w167986.v189870 e (w699186 e v) w573381 hT⟩

theorem w332342.w044907 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.v160903)
    (h : A.w332342 ι (w904492.w264436 U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.w509441 U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.w044907 hU

omit [Fintype ι] in
private theorem w815973 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * w223589 R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, w223589]

private theorem w500783 (e : ι ≃ κ) (S : A.M.Sub ι) : w322504.w553964 (v639631 e S) = w322504.w553964 S := by
  refine le_antisymm (w322504.w300050 _ _) ?_
  simpa only [w901829.w810751 rfl] using w322504.w300050 (w223589 ℚ e.symm) (v639631 e S)

theorem w332342.v639631 (h : A.w332342 ι S a c X y) (e : ι ≃ κ) :
    A.w332342 κ (v639631 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact w332342.nil κ _ _ _
  | step p v S a c X y w573381 hX =>
    have h₁ : w373349 (w163880 (p.trans e) v) (v639631 e S) = w373349 (w163880 p v) S := by
      simp only [w373349, v639631, v747052.Sub.v708928]
      congr 1
      rw [w815973]
      ext j k
      simp [w837720, w163880]
    have h₂ : A.w752167 (w163880 (p.trans e) v) (v639631 e S) = A.w752167 (w163880 p v) S := by
      simp only [w752167]
      congr 1
      funext ℓ
      rw [← A.w018713 ℓ e (Equiv.refl _) (w163880 p v) S]
      rfl
    have := w332342.step (p.trans e) v (v639631 e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using w573381) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, w500783] at this
    simpa using this

theorem w332342.shift (h : A.w332342 ι S a c X y) (α : ℝ) :
    A.w332342 ι S (fun j => a j + α) c X (y + α * w322504.w553964 S) := by
  induction h with
  | nil ι S a c =>
    rw [w901829.w791961 S ⊥, w322504.w629957, mul_zero, add_zero]
    exact w332342.nil ι _ _ _
  | step e v S a c X y w573381 _ ih =>
    convert w332342.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [w573381 j hj]) ih
      using 1
    ring

private theorem w877953 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem w332342.v655071 (h : A.w332342 ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.w332342 ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, w332342.nil ι _ _ _⟩
  | step e v S a c X y w573381 _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, w332342.step e v S a (fun j => c j + c' j) X y' w573381 ?_⟩
    · have := w877953 (c (e none)) (c' (e none))
      rw [w167928.w511748 e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end v746865
end w357961
