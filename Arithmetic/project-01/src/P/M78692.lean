import P.M46522

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w367032

theorem w346928 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w991282 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem w857663 (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (w781849 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [w781849, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem w785389 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ} (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.w915440 (j + 1)).map (w837720 A.F (w781849 p (j + 1))) =
      (E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    show ((E.w492462 : ℤ) - ⌈(E.w492462 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.w492462 : ℝ) - j⌉ = (E.w492462 : ℤ) - j := by
      rw [show (E.w492462 : ℝ) - j = (((E.w492462 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.w542641 hp, hidx]
  exact congrArg (fun t => (E.w915440 (j + 1)).map t) (w805920 (Int.castRingHom A.F) p (j + 1))

end w367032

open w367032 in
theorem w523533 : ∀ (_ : w439130.w906888.v602443.w514021.w538283), w219998 := by
  intro w858821 A k E p j hcop hp hj
  have pos := w991282 hcop
  have K := w858821 A (w781849 p (j + 1)) (E.w915440 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (w346928 A E (j + 1)) (pow_ne_zero j (by omega)) (w857663 p j)
  rw [w785389 A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : w894435 (j + 1 + 1) ≤ w894435 (4 * E.w492462 + 1) := w818903 (by omega)
  have h₀ := w075866 (4 * E.w492462 + 1)
  have hK : v542752 A (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤
      w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j)) * (j * ht p) + 2 * w894435 (j + 1 + 1) := by
    unfold v542752
    rw [ht, w785389 A E hp j]
    exact K
  linarith

end w439130.w906888.v602443.w237942
