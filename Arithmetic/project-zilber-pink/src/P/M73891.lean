import P.M35247
import P.M91571
import P.M71608

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w523430
open w581521 Matrix MvPolynomial Filter Topology w632733.K
open W (v426578 w039537 v592540)
open w240050 (w608761)
variable {D : w063846} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {y : w295602 D.n ℝ}
  {u : w295602 D.n ℝ → σ → ℂ} {η : w295602 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : w295602 D.n ℝ → ℂ}
theorem w029398 (h : ∀ o, D.w387038 M w (u · o)) (p : P.IsHomogeneous j) : D.w387038 M (w * j) fun y => eval (u y) P :=
  w001615 (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem w673240 (h : D.w387038 M k f) (h' : D.w387038 M k g) : D.w387038 M k fun y => f y - g y :=
  w212795 (w249380 Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.w387038 M k (![f, fun y => -1 * g y] i))).2 ⟨h, w793679 _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem w162713 (h : v568754.w654877 D M η w) (i) : D.w387038 M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem w473835 [Fintype κ] {v : w295602 D.n ℝ → κ → ℂ} (h : w806956 D w v) (p : 0 < k) : w806956 D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (w625244 _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : Fin (v426578 D + 1) → ℂ := Fin.cons (f y) fun i => v592540 D (β i) f y
variable (c : w688233 D β cd)
include c
theorem w664255 [Fintype σ] (h : ∀ o, D.w750543 (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => v592540 D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.w650717 h P m i).symm)
theorem w152799 [Fintype σ] (h : ∀ o, D.w750543 (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (w664255 c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.w215410 (g := fun _ => 0) z m i).trans (by simp [v592540])))
theorem w128747 {u : w295602 D.n ℝ → Option (Fin (v426578 D + 1)) → ℂ} {P} (h : ∀ o, D.w750543 (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (w579066 : W.v778588 D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (w244202 p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.w979629 (w690205 (RingHom.id ℂ) h _) (c.w630400 fun i => h (some i)) fun x q => w079626 (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => w579066 (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using w152799 c h p z q
end w399838.w561525.w523430
