import P.M39488

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w415856
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem w281695 {L : Type} [w694147 L] (v : w877358 L) (x0 x1 z : w560912 L) (m : ℝ≥0) (X c : ℝ)
    (w966046 : w225675 x0.w219048 = X) (hX1 : w225675 x1.w219048 = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.v885041 (m • z))) :
    dist (v.v885041 (m • x0)) (v.v885041 (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have w214124 : 0 ≤ X := w966046 ▸ w603083 _
  have m0 : (0 : ℝ) ≤ m := m.2
  have w305471 : dist (v.v885041 (m • x0)) (v.v885041 (m • z)) ≤ 2 * m := by
    refine (v.w453492 _ _).1.trans ?_
    rw [w560912.w500733, w560912.w500733, w903466.v039638]
    have h : dist x0.w219048 z.w219048 ≤ 2 := (w560912.w473092 v.w136977 x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.v885041 (m • x0)) v887503.o = m * X := by
    rw [v.w128974, w560912.w500733, w903466.w889675, w966046]
  have ho : dist (v.v885041 (m • z)) v887503.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.v885041 (m • z)) (v.v885041 (m • x0)) v887503.o,
        dist_comm (v.v885041 (m • z)) (v.v885041 (m • x0))]
  have hvol := (v.w453492 (m • z) (m • z)).2.1
  have w427330 := (v.w429547 (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.v885041 (m • z)) = m * v.b x1 (v.v885041 (m • z)) := by
    have h := v.w110835 m 0 x1 (v.v885041 (m • z))
    rwa [w560912.w352774] at h
  rw [bs, w560912.w500733, w903466.w889675, hX1] at w427330
  have d0 := dist_nonneg (x := v.v885041 (m • z)) (y := v887503.o)
  have sq : dist (v.v885041 (m • z)) v887503.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.v885041 (m • z)) (v.v885041 (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.v885041 (m • x0)) (v.v885041 (m • z)) (v.v885041 (m • x1))]

theorem w930656 (w479898 : w780269) (w674138 : w134188) (w047677 : w651097) : w415856 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w254398 : F.v364617 (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have w338928 := w479898 F (0, 1) w254398
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.w161648 F.E (by simpa [v385319] using w338928)
  have w181890 : F.E.w492462 = k * ρ := by simp [w904492.v999155.w492462, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.w501155]; exact d.w316874 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890, F.w634693,
        w194980.v764731]
    push_cast
    ring
  dsimp only
  have w336813 : F.v364617 ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have w178085 := w479898 F ((u : ℤ), 1) w336813
  obtain ⟨w194628, w338032, -, -⟩ := w674138 F S (0, 1) hy w254398
  obtain ⟨z, w001209, -, w833574, w662402⟩ := w352097.w317189 d w194628 ((k : ℝ≥0)⁻¹)
  have w620119 : w904492.w327685 z (ρ + 1) := by
    have h := w662402 _ w338032
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [v385319] using w178085) w001209 w620119
  have w130284 := w904492.w130284 A.mass F.E.tov999155 hk 1 (by simp) (by simpa [v385319] using w338928) k (by simp)
      (by positivity) z (ρ + 1) w620119
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at w130284
  have short := w560912.w473092 (A.pl ℓ).w136977 z ((k : ℝ≥0)⁻¹ • F.E.v892529 (0, 1))
  rw [w560912.w500733] at short
  have e0 : F.v892529 (0, 1) = F.E.v892529 (0, 1) := by
    simp only [w194980.v892529, v385319, Int.cast_zero, Int.cast_one]
  have e1 : F.v892529 ((u : ℤ), 1) = F.E.v892529 (((u : ℤ) : ℚ), 1) := by
    simp only [w194980.v892529, v385319, Int.cast_one]
  have w496533 : dist z ((k : ℝ≥0)⁻¹ • F.E.v892529 (0, 1)) ≤ 2 := by rw [← e0]; exact w833574
  have w279962 : 0 ≤ w225675 (F.E.v892529 (0, 1)).w219048 := w603083 _
  have hQ : w225675 (F.E.v892529 (0, 1)).w219048 ^ 2 / k - 2 * w225675 (F.E.v892529 (0, 1)).w219048 ≤
      (F.E.h A.mass).w625229 1 z (ρ + 1) - z.v463997 * ∑ v, (F.E.z v).v463997 := by
    nlinarith [w130284, mul_le_mul_of_nonneg_right (short.trans w496533) w279962]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((w225675 (F.v892529 (0, 1)).w219048 / k) ^ 2 - 2 * (w225675 (F.v892529 (0, 1)).w219048 / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.v892529 ((u : ℤ), 1))
          ((A.pl ℓ).v885041 (m • z)) := by
    have h := (A.pl ℓ).w110835 (k : ℝ≥0)⁻¹ 0 (F.v892529 ((u : ℤ), 1)) ((A.pl ℓ).v885041 (m • z))
    rw [w560912.w352774, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (w225675 (F.E.v892529 (0, 1)).w219048 ^ 2 / k - 2 * w225675 (F.E.v892529 (0, 1)).w219048) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.v892529 (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).v885041 (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have w966046 : w225675 ((k : ℝ≥0)⁻¹ • F.v892529 (0, 1)).w219048 = w225675 (F.v892529 (0, 1)).w219048 / k := by
    rw [w560912.w500733, w903466.w889675, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : w225675 ((k : ℝ≥0)⁻¹ • F.v892529 ((u : ℤ), 1)).w219048 = w225675 (F.v892529 (0, 1)).w219048 / k := by
    rw [w560912.w500733, w903466.w889675, w047677 F _ _ w336813 w254398, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (w281695 (A.pl ℓ) _ _ z m _ _ w966046 hX1 w833574 hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem w972610 : w080748 := fun _ _ _ w479898 w674138 w047677 => w930656 w479898 w674138 w047677

end w439130.E.v902892.w727035.w415856
