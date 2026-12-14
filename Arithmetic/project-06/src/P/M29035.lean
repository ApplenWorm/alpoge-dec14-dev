import P.M44601

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w204108

variable {n : ℕ}

def w028521 (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * v376252 Bool n κ x y * b y

def w209535 (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem w894822 (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    w028521 κ (a + a') b = w028521 κ a b + w028521 κ a' b := by
  simp only [w028521, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem w426650 (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    w028521 κ a (b + b') = w028521 κ a b + w028521 κ a b' := by
  simp only [w028521, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem w662290 (κ : ℝ) (q r : Bool × Fin n) :
    w028521 κ (w209535 q) (w209535 r) = v376252 Bool n κ q r := by
  simp only [w028521, w209535, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w707550 (h : 0 < n) : w685963 (⟨0, h⟩ : Fin n) = w209535 (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [w685963, w209535, Fin.ext_iff]

theorem w817554 {k : ℕ} (h : k + 1 < n) :
    w685963 (⟨k + 1, h⟩ : Fin n) = w209535 (false, ⟨k + 1, h⟩) + w209535 (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [w685963, w209535, Fin.ext_iff]

theorem w106081 (h : 0 < n) :
    w176423 (⟨0, h⟩ : Fin n) = w209535 (false, ⟨0, h⟩) + w209535 (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [w176423, w209535, Fin.ext_iff]

theorem w778430 {k : ℕ} (h : k + 1 < n) :
    w176423 (⟨k + 1, h⟩ : Fin n) = (w209535 (false, ⟨k + 1, h⟩) + w209535 (true, ⟨k + 1, h⟩)) +
      (w209535 (false, ⟨k, by omega⟩) + w209535 (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [w176423, w209535, Fin.ext_iff]

end w204108

open w204108 in
theorem w169287 : w204108 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j w512847 hw
  have key : ∀ a b, w530770 (ξ Z w a) (ξ Z w b) = w028521 κ a b := fun a b => hξ.gram Z w a b w512847 hw
  rw [← w206583, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [w707550 hj, w106081 hj]
    simp only [w894822, w426650, w662290]
    simp [v376252]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [w817554 hj, w778430 hj]
    simp only [w894822, w426650, w662290]
    simp [v376252]
    exact ⟨by ring, by ring, by ring⟩

end w439130.w906888.w565755.w569116
