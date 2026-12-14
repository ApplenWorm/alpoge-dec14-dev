import P.M01939

section

noncomputable section
namespace w403962.w487073
open _root_.NumberField Height Module w351061 MvPolynomial

namespace v294081
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem w557432 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [w439130.V.v294081.val, hx]

theorem v767216 : z.val 0 = 0 :=
  (w557432 z z.A.zero_mem).trans (map_zero z.φ)

theorem v511997 : z.val 1 = 1 :=
  (w557432 z z.A.one_mem).trans (map_one z.φ)

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy, ← map_add]
  rfl

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy, ← map_mul]
  rfl

theorem v122144 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [v767216]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← v939105 z hx hx', mul_inv_cancel₀ h0, v511997]

theorem v422543 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := v939105 z hy hy'
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

theorem v009364 (n : ℕ) : z.val (n : K) = n :=
  (w557432 z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem v245946 (a : ℤ) : z.val (a : K) = a :=
  (w557432 z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem w221808 [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := v939105 z hr (natCast_mem z.A r.den)
  rw [e, v245946, v009364] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem w921950 {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, v245946 z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [v854966 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [v939105 z hp.1 (he i), hp.2]⟩

end v294081

section Height
variable {F : Type} [Field F] [NumberField F]

theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w158926 : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem w658758 : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem w212495 (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem w120988 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem w229109 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [w158926]
  | succ n ih =>
    have h := w080101 (n : F) 1
    rw [w658758] at h
    push_cast
    linarith

theorem w385536 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [w120988] using w229109 n

theorem w077611 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := w748277 (r.num : F) (r.den : F)⁻¹
  rw [w212495, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := w385536 (F := F) r.num
  have := w229109 (F := F) r.den
  linarith

theorem w441119 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w604196 (P : Pair) (z : w439130.V.v294081 P.K F) : 0 ≤ w313817 P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end w403962.w487073
