import P.M79380
import P.M96925

namespace w439130.D.w363232

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def w623612 (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.v121055 (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.w476123 (h : Poly y e a) : w623612 y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.w986759 (h : Poly y e a) : w623612 y e a := Nat.lt_two_pow_self.le.trans h.w476123
theorem w623612.mono (h : w623612 y e a) (he : e ≤ e') : w623612 y e' a := h.trans (Poly.w476123 (Poly.mono le_rfl he))
theorem w623612.mul (h : w623612 y e a) (h' : w623612 y e' b) : w623612 y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).w476123
theorem w623612.add (h : w623612 y e a) (h' : w623612 y e' b) : w623612 y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (w623612.mul (y := y) le_rfl le_rfl)
theorem w623612.v121055 (h : w623612 y e a) : w623612 y e (a - b) := (Nat.sub_le _ _).trans h
theorem w623612.pow (h : w623612 y e a) (h' : Poly y e' b) : w623612 y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').w476123
theorem w623612.v038148 (h : Poly y e a) : w623612 y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.w986759.pow h)

theorem w230112 (a N d : ℕ) :
    w272355 v823908.v088870 w949398 (w961348 w322994) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have w986238 := ha.w986759
  have w240417 := hN.w986759
  have w644468 := hd.w986759
  generalize a + N + d = y at ha hN hd w986238 w240417 w644468 ⊢
  have h : Poly y 190 (w949398 (w040448 a N d)) ∧ w623612 y 100 (w961348 w322994 a N d) := by
    delta w949398 w330191 w148855 w066321 w040448 w117922 w961348 w316249 w528330 w998672 w639034 w713290 w450743 w712640
      w579948 w322994 w639024 w943011 w722248 w561450 w392837 w843190
      v989661 w355979
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply w623612.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.v121055 | apply Poly.pow | apply w623612.add
          | apply w623612.mul | apply w623612.v121055 | apply w623612.pow | apply w623612.v038148 | apply Poly.w986759
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : w623612 y _ (v823908.v088870 (w949398 (w040448 a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.w476123
  have one : w623612 y 1 1 := (Poly.const 1 one_le_two).w986759
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.w986759)).add one)).mono (by norm_num)

end w439130.D.w363232

namespace w439130.D

theorem w976384 : w151421 fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (w706350 v823908.w488247 w054233 (w358344 w326318) w017148 w566367 a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w363232.w230112 a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ w351061.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ v152075 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ v088786 lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := v896959.w421693 F
        linarith [h₀ α, h₀ β]))

end w439130.D
