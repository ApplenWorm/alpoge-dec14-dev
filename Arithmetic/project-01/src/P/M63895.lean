import Mathlib
set_option autoImplicit false

namespace w675311.w945029
open MvPolynomial Matrix
variable {N c : ℕ} {A : Type} [CommRing A] (G : Fin c → MvPolynomial (Fin N) A)
theorem hom {d : ℕ} (h : ∀ i, (G i).IsHomogeneous d) (κ : Fin c → Fin N) : (of fun i j => pderiv (κ j) (G i)).det.IsHomogeneous (c * (d - 1)) := by
  rw [det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  rw [← map_intCast (C : A →+* MvPolynomial (Fin N) A)]
  refine IsHomogeneous.C_mul ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => pderiv (κ i) (G (s i))) (fun _ => d - 1) fun i _ => (h _).pderiv
variable (κ : Fin (c + 1) → Fin N)
theorem row (f : MvPolynomial (Fin N) A) : (of fun i j => pderiv (κ j) ((Fin.cons f G : Fin (c + 1) → _) i)).det =
    ∑ j : Fin (c + 1), pderiv (κ j) f * (C ((-1) ^ j.1) * (of fun i l => pderiv (κ (j.succAbove l)) (G i)).det) := by
  rw [det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, map_neg, map_one, mul_left_comm, mul_assoc]
  rfl
theorem v957874 (f : MvPolynomial (Fin N) A) (w : Fin (c + 1) → MvPolynomial (Fin N) A) : ∑ j, pderiv (κ j) f * w j = ∑ i, pderiv i f * ∑ j, pderiv (κ j) (X i) * w j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [pderiv_X, Pi.single_apply]
theorem v102653 {e : ℕ} {w : Fin (c + 1) → MvPolynomial (Fin N) A} (h : ∀ j, (w j).IsHomogeneous e) (i : Fin N) : (∑ j, pderiv (κ j) (X i) * w j).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun j _ => by simpa using ((isHomogeneous_X A i).pderiv (i := κ j)).mul (h j)
theorem v187697 (κ : Fin c → Fin N) (j i : Fin N) (h : i ∉ Set.range κ) : (of fun a b => pderiv ((Fin.cons j κ : Fin (c + 1) → _) b) ((Fin.cons (X i) G : Fin (c + 1) → _) a)).det =
    if i = j then (of fun a b => pderiv (κ b) (G a)).det else 0 := by
  rw [row, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by rw [Fin.cons_succ, pderiv_X_of_ne fun e => h ⟨l, e.symm⟩, zero_mul]]
  simp [pderiv_X, Pi.single_apply]
theorem v182749 {B : Type} [CommRing B] (ψ : A →+* B) (f : MvPolynomial (Fin N) A) :
    (of fun i j => pderiv (κ j) ((Fin.cons (MvPolynomial.map ψ f) fun a => MvPolynomial.map ψ (G a) : Fin (c + 1) → _) i)).det =
      MvPolynomial.map ψ (of fun i j => pderiv (κ j) ((Fin.cons f G : Fin (c + 1) → _) i)).det := by
  rw [RingHom.map_det]
  exact congrArg det (Matrix.ext fun i j => Fin.cases pderiv_map (fun _ => pderiv_map) i)
theorem w999366 (i : Fin c) : (of fun a j => pderiv (κ j) ((Fin.cons (G i) G : Fin (c + 1) → _) a)).det = 0 := det_zero_of_row_eq (Fin.succ_ne_zero i) rfl
end w675311.w945029
