import P.M64586

namespace w595962

open w242173.K w242173.K.w561525 Matrix Height

theorem w637250 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem w368857 (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem w480518 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : w421579 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : w529675 ν N) :
    ∃ (n : ℤ) (r : w529675 ν M), v779970 N Ω (v422919 M l) b = ex (1 / M ^ 2) ^ n * w071700 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, v749107 b = (M : ℝ)⁻¹ • w502884 u := ⟨(j : ℤ) • up b, by
    rw [w971033, w586524, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := v040221 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : w529675 ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : v422919 M l + v749107 b = v749107 r + w502884 q := by
    rw [v422919, hu, ← smul_add, ← w240570, hq, w240570, w586524, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← w971033]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [w791820 h, v159054, e, w458608 h, ← w158689, ← w958366, ← mul_assoc, ← w958366, ← w368857, w071700]
  congr 2
  rw [hu, w971033 r, v422919, w370283, w542873, w542873, w319795, w319795]
  push_cast
  field_simp
  ring

theorem w692273 : w028547 := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  choose n r hr using w480518 z.w499241 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← w368857, w001669 (t := 0) 1 (by push_cast; field_simp; ring),
      w287139])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, w568087, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (w637250 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end w595962
