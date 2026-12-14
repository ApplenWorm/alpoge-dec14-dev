module

public import P.M03765

@[expose] public section

noncomputable section
namespace w357961
namespace v767560
variable {X : Type*} [MetricSpace X]

def w692470 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def w693195 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def w109419 {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem w170246 (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem w708552 (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem w047164 (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem w299179 (x : (Fin (q + 1) → Bool) → X) : w692470 x = ∑ s : Fin q → Bool,
    (dist (w109419 x true s) (w109419 x false fun i => !s i) ^ 2 +
      dist (w109419 x false s) (w109419 x true fun i => !s i) ^ 2) := by
  simp only [w692470, w170246, w047164, w109419, Bool.not_true, Bool.not_false]

theorem w547965 (x : (Fin (q + 1) → Bool) → X) : w693195 x = w693195 (w109419 x true) +
    w693195 (w109419 x false) + 2 * ∑ s, dist (w109419 x true s) (w109419 x false s) ^ 2 := by
  simp only [w693195, w170246, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, w109419, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [v767560 X]

theorem w695284 (x : (Fin (q + 1) → Bool) → X) : w692470 x ≤ w692470 (w109419 x true) +
    w692470 (w109419 x false) + 2 * ∑ s, dist (w109419 x true s) (w109419 x false s) ^ 2 := by
  have flip := w708552 fun s => dist (w109419 x true s) (w109419 x false s) ^ 2
  rw [w299179, two_mul]
  nth_rewrite 1 [← flip]
  simp only [w692470, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := w282220 (w109419 x true s) (w109419 x false s) (w109419 x false fun i => !s i)
    (w109419 x true fun i => !s i)
  rw [dist_comm (w109419 x false fun i => !s i), dist_comm (w109419 x true fun i => !s i) (w109419 x true s)]
    at four
  linarith

theorem w555814 (x : (Fin q → Bool) → X) : w692470 x ≤ w693195 x := by
  induction q with
  | zero =>
    have w118672 (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [w692470, w693195, w118672]
  | succ q ih =>
    have step := w695284 x
    rw [w547965]
    linarith [ih (w109419 x true), ih (w109419 x false)]

end v767560
end w357961
