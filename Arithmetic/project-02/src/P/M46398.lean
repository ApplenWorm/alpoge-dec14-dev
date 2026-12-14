import P.M31453

noncomputable section
namespace w439130.v240138.w307511
open w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem v976526 (P : v921748 k F) : P.v121985 (1 : F) = 0 := by simpa using P.w621130 1

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem v755959 (P : v921748 k F) (z : F) : P.v121985 (-z) = P.v121985 z := by simp [v921748.v121985, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem v182947 (P : v921748 k F) (z : F) (n : ℕ) : P.v121985 (z ^ n) = n * P.v121985 z := by
  rw [← zpow_natCast, P.w674486]

theorem w844344 {d : Derivation k F F} (hd : d ≠ 0) (P : v921748 k F) {y : F} (w253539 : y ≠ 0) (hy : P.1 y < 1) :
    P.v121985 (d y) = P.v121985 y - 1 + P.v121985 (d P.u) := by
  obtain ⟨-, w780697, u0⟩ := P.w622521
  have e1 : 0 < P.v121985 y := (P.v456744 w253539).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.v121985 y = n + 1 := ⟨(P.v121985 y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.v121985 (P.u ^ (n + 1)) = n + 1 := by rw [v182947, w780697]; push_cast; ring
  have w579066 : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero w253539 un
  have w613618 : P.v121985 (y / P.u ^ (n + 1)) = 0 := by
    have := P.v232594 w579066 un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have w247127 : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.w719894 w579066, w613618]; simp
  have h := w910393 hd P w247127 (n := n)
  rw [div_mul_cancel₀ y un] at h
  have w283628 : d P.u ≠ 0 := (w985506 hd P w780697).1
  have e : P.v121985 (d y) = P.v121985 (P.u ^ n * d P.u) := by
    simp only [v921748.v121985, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.v232594 (pow_ne_zero _ u0) w283628, v182947, w780697, hn]
  ring

def w802353 (x : F) (P : v921748 k F) : ℤ := P.v121985 (x - algebraMap k F (P.ev x))

theorem w779733 {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : w385141 k F} (hC : w714403 d C) (P : v921748 k F) : C P = w802353 x P - 1 := by
  rw [hC P, w802353]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have w253539 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have w738747 : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := w844344 hd P w253539 (P.w350113 h)
    rw [w738747, v976526] at this
    linarith
  · rw [P.w694623 h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have w253539 : x⁻¹ ≠ 0 := inv_ne_zero x0
    have w981868 : P.v121985 x⁻¹ = - P.v121985 x := by rw [← zpow_neg_one, P.w674486]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have w738747 : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := w844344 hd P w253539 hy
    rw [w738747, v755959, v182947, w981868] at this
    push_cast at this
    linarith

end w439130.v240138.w307511
