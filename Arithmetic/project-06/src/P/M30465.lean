module
public import P.M78551
public import P.M43155
public import P.M29212
public import P.M91905
public import P.M76427
public import P.M56969
public import P.M42481
public import P.M73662
public import P.M27045

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma w122808 {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma w606585 {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem w158410 (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ w012249 p) ∧
      w166815 p (2 * p) (fun τ => (p : ℂ) ^ 24 * w579167 p a b τ) β ∧
      y ∈ w012249 p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (w571196 p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with w215133
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := w265690 p a - w265690 p b with w527052
  obtain ⟨d, w579870, hd⟩ := w131095 p hp
  set w396367 := PowerSeries.map (Int.castRingHom ℂ) d with w745115
  have hS := ((w712802 p a ha).v121055 (w712802 p b hb)).v305283 ((p : ℂ) ^ 2 / c)
  have w478351 : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * w265690 p a - PowerSeries.C c * w265690 p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [w527052, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [w478351] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (w396367 * w396367), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := w048394 p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have w329734 : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have w195663 : PowerSeries.constantCoeff w396367 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w745115, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, w579870, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (w396367 * w396367) with w540422
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (w396367 * w396367) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', w540422]
    ring
  have w217354 : w396367 ∈ (PowerSeries.map (w012249 p).subtype).range :=
    w122808 fun n => by
      rw [w745115, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have w846914 :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (w012249 p).subtype).range :=
    w122808 fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact w294435 p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    w606585 (mul_mem (pow_mem w846914 12) (mul_mem w217354 w217354)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [w579167, w717956, w215133]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, w540422]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, w195663, mul_one, ← w329734]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end w387988.v752461
