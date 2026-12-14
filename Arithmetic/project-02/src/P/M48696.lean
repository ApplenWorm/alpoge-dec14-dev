module
public import P.M39036
public import P.M99957
public import P.M10417

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] [IsAlgClosed k] [w523590 k K]

private theorem w671105 {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem w740229 {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace w794575
variable {M : w794575 p k K A} {E : α → A} {P : v921748 k K} (hx : w903725 k M.v929462) {φ ψ : M.Lift}
include hx

theorem v024771.w749371 (hφ : M.v024771 E P φ)
    (h : P.1 (ψ.v645221 M.coord - φ.v645221 M.coord) ≤ WithZero.exp (-(p * w963748 k M.v929462 P))) :
    M.v024771 E P ψ := by
  intro b hb a
  have hd := w853243 hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.w819424, map_mul, map_inv₀]
    have w055743 : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ w055743
  have hD := w905198 hx P hr
  have hsub := M.w947995 hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (w963748 k M.v929462 P) ^ p * WithZero.exp (-(p * w963748 k M.v929462 P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem v024771.v796781 (hc : M.w636625 E P) (hφ : M.v024771 E P φ) (hψ : M.v024771 E P ψ) :
    P.1 (ψ.v645221 M.coord - φ.v645221 M.coord) ≤ WithZero.exp (-(p * w963748 k M.v929462 P)) := by
  obtain ⟨z, hz, w441784⟩ := hc
  have hd := w853243 hx
  have h1 := ((w516121.1 hz) φ hφ).2
  have h2 := ((w516121.1 hz) ψ hψ).2
  have hle : P.1 (ψ.v645221 z - φ.v645221 z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.w947995 hd φ ψ z, map_mul, map_pow, w441784, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (w740229 hle).trans_eq (mul_one _)

theorem v024771.w706475 (hφ : M.v024771 E P φ) {u : A} (hu : w093574 k M.v929462 (M.red u) ≠ 0)
    (h : P.1 (φ.v645221 u) ≤ P.1 (w093574 k M.v929462 (M.red u)) ^ p * WithZero.exp (-(p * w963748 k M.v929462 P)))
    (hψ : ψ.v645221 u = 0) : M.v024771 E P ψ := by
  refine v024771.w749371 hx hφ ?_
  have hd := w853243 hx
  have hsub := M.w947995 hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (w093574 k M.v929462 (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact w671105 hD h

theorem v024771.w700853 (hφ : M.v024771 E P φ) {u : A} (hu : u ∈ M.w557198 E P)
    (h : P.1 (w093574 k M.v929462 (M.red u)) = WithZero.exp (w963748 k M.v929462 P)) (hψ : ψ.v645221 u = 0) :
    M.v024771 E P ψ := by
  refine v024771.w706475 hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((w516121.1 hu) φ hφ).2

theorem v024771.w064146 (hc : M.w636625 E P) (hφ : M.v024771 E P φ) :
    P.1 (M.v929462 ^ (p - 1) + w093574 k M.v929462 (φ.v645221 M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * w963748 k M.v929462 P) := by
  obtain ⟨z, hz, w441784⟩ := hc
  have hd := w853243 hx
  obtain ⟨w333658, w922698⟩ := (w516121.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * w093574 k M.v929462 (M.red z) + w093574 k M.v929462 (φ.v645221 z)) ≤
      WithZero.exp (w963748 k M.v929462 P) := by
    refine Valuation.map_add_le _ ?_ (w905198 hx P w922698)
    rw [map_mul, map_pow, w441784]
    exact mul_le_of_le_one_left' (pow_le_one' w333658 _)
  rw [M.w849625 _ hd φ z, map_mul, map_pow, w441784, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (w740229 hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end w794575
end w439130.w250134
