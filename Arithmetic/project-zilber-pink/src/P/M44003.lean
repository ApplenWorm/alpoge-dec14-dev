module
public import P.M43957

@[expose] public section

namespace w439130.w611278

private lemma w047988 {g : ℕ} (M k : ℕ) (c : w935068 g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma w275574 {g : ℕ} (M k : ℕ) (c : w935068 g M) :
    ‖w566588 M k c‖ = 1 := by
  rw [w566588, w047988]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma w709250 {g M : ℕ} (hM : 0 < M) (c : w935068 g M) :
    w935257 hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [w935257, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma w876080 {g M : ℕ} (c : w935068 g M) : w566588 M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [w566588, h]

theorem w230246 : w518047 :=
  fun _ _ hM k => ⟨w275574 _ k, w709250 hM, w876080⟩

end w439130.w611278
