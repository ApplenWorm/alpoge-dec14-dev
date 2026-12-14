module
public import P.M89310
public import P.M94846

@[expose] public section

namespace w387988.w206840

open Polynomial

private theorem w966997 (n : ℤ) : w707597 (n ^ 2) := fun _ hp hdvd =>
  pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2

private theorem w747545 (x : ℕ → ℤ) (M : ℕ)
    (hx : ∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) :
    ∀ i < M, x i ^ 2 = (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2
  | 0, _ => by ring
  | 1, _ => by push_cast; ring
  | i + 2, hi => by
    have h₀ := w747545 x M hx i (by omega)
    have h₁ := w747545 x M hx (i + 1) (by omega)
    push_cast at h₀ h₁ ⊢
    linear_combination hx i hi + 2 * h₁ - h₀

private theorem w728012 {G : ℕ → ℕ} (hG : w300285 G) :
    w727275 G := by
  intro r hr f hfm hfd w596599 w462571
  refine hG r f 1 hfm.isPrimitive (hfd ▸ hr) hfd.le
    ((w436658 f hfm).mp w596599) one_ne_zero (one_dvd _) fun i hi => ?_
  exact Or.inr fun p hp w527694 _ => w462571 i hi p hp w527694

private theorem w737227 {G : ℕ → ℕ} (hG : w727275 G) :
    w302087 (G 2) := by
  intro M hM x hx
  have hsq := w747545 x M hx
  generalize x 1 ^ 2 - x 0 ^ 2 - 1 = a at hsq
  generalize x 0 ^ 2 = b at hsq
  have w795580 : (X ^ 2 + C a * X + C b : ℤ[X]).degree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + C a * X + C b : ℤ[X]).Monic := by monicity!
  have hdisc : (X ^ 2 + C a * X + C b : ℤ[X]).discr = 0 := by
    by_contra h
    refine hG 2 one_le_two _ hmonic (natDegree_eq_of_degree_eq_some w795580)
      ((w436658 _ hmonic).2 h) fun i hi => ?_
    have := hsq i (by omega)
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [show (i : ℤ) ^ 2 + a * i + b = x i ^ 2 by linear_combination -this]
    exact w966997 _
  rw [discr_of_degree_eq_two w795580] at hdisc
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hdisc
  norm_num at hdisc
  obtain ⟨c, rfl⟩ : Even a :=
    (Int.even_pow' two_ne_zero).mp ⟨2 * b, by linear_combination hdisc⟩
  have hb : b = c ^ 2 :=
    mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination -hdisc)
  exact ⟨c, fun i hi => by rw [hsq i hi, hb]; ring⟩

theorem w717313 : w288734 := fun _ hG =>
  have hP := w728012 hG
  ⟨hP, w737227 hP⟩

end w387988.w206840
