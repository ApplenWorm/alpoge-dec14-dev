module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {L : Type} [Field L] [Algebra k L] {M : ℕ}
  {Λ : Finset (Fin (r + 1))} {b : Fin (r + 1)} {x y : Fin (r + 1) → L}

theorem w111099 (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    w398704 M (c + c') Λ b x y = w398704 M c Λ b x y + w398704 M c' Λ b x y := by
  simp only [w398704, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, add_div]

theorem w544050 (c c' : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    w398704 M (c - c') Λ b x y = w398704 M c Λ b x y - w398704 M c' Λ b x y := by
  simp only [w398704, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem w100406 {α : Type} (s : Finset α) (c : α → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    w398704 M (∑ i ∈ s, c i) Λ b x y = ∑ i ∈ s, w398704 M (c i) Λ b x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w398704]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, w111099, ih]

theorem w393709 (a : Fin (r + 1)) (p : MvPolynomial (Fin (r + 1)) k) :
    w398704 M (Pi.single a p) Λ b x y = aeval x p * (if a ∈ Λ then x b / x a else 1) * y a / x b ^ (M + 1) := by
  classical
  simp only [w398704]
  congr 1
  rw [Finset.sum_eq_single a (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem w428873 (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (j : ℕ) (hb : x b ≠ 0) :
    w398704 (M + j) (fun l => c l * X b ^ j) Λ b x y = w398704 M c Λ b x y := by
  simp only [w398704, map_mul, map_pow, aeval_X]
  have h : ∀ l, aeval x (c l) * x b ^ j * (if l ∈ Λ then x b / x l else 1) * y l =
      x b ^ j * (aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) := fun l => by ring
  simp only [h, ← Finset.mul_sum]
  rw [show M + j + 1 = (M + 1) + j by omega, pow_add]
  field_simp

end w387988.w430892
