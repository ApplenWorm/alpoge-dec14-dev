module
public import P.M94780

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma w814543 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : w935068 g M) : w667951 M τ c = w983426 M 1 τ c := by
  unfold w667951 w304546 w983426
  refine tsum_congr fun n => ?_
  simp [w302433]
  rfl

private lemma w380916 (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) :
    w983426 M (C a * Q) τ c = a * w983426 M Q τ c := by
  unfold w983426
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [w302433, eval_mul, eval_C, mul_assoc]

private lemma w117819 (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma w469590 (p : w574215 g) :
    w825032 (w629181 p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [w825032, w629181, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, w117819, map_mul, map_ofNat]
  ring

theorem w224834 : w655326 := by
  intro hreg g M τ c
  refine ⟨w814543 M τ c, fun hτ p => ?_⟩
  have w990265 : (fun t : ℂ => w667951 M (τ + t • w629181 p) c) =
      fun t : ℂ => w983426 M 1 (τ + t • w629181 p) c :=
    funext fun t => w814543 M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (w629181 p)
  have w713276 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold w424508
  rw [w990265, hd.deriv, one_mul, w469590, w380916,
    mul_div_cancel_left₀ _ w713276]

end w439130.w611278
