import P.M94647
import P.M24585

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

def w342493 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n),
    A.w152852 y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.w247197 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).v885041 (m • (k : ℝ≥0)⁻¹ • F.v368323 (0, 1)))
            ((A.pl ℓ).v885041 (m • (k : ℝ≥0)⁻¹ • F.v368323 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (w225675 (F.v368323 (0, 1)).w219048 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem w232201 {L : Type} [w694147 L] (v : w877358 L) (x₀ x₁ z : w560912 L)
    (m : ℝ≥0) (X c : ℝ) (w640087 : w225675 x₀.w219048 = X) (hX₁ : w225675 x₁.w219048 = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.v885041 (m • z))) :
    dist (v.v885041 (m • x₀)) (v.v885041 (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := w640087 ▸ w603083 _
  have hm : (0 : ℝ) ≤ m := m.2
  have w305471 : dist (v.v885041 (m • x₀)) (v.v885041 (m • z)) ≤ 2 * m := by
    refine (v.w453492 _ _).1.trans ?_
    rw [w560912.w500733, w560912.w500733, w903466.v039638]
    have h : dist x₀.w219048 z.w219048 ≤ 2 :=
      (w560912.w473092 v.w136977 x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.v885041 (m • x₀)) v887503.o = m * X := by
    rw [v.w128974, w560912.w500733, w903466.w889675, w640087]
  have ho : dist (v.v885041 (m • z)) v887503.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.v885041 (m • z)) (v.v885041 (m • x₀)) v887503.o,
      dist_comm (v.v885041 (m • z)) (v.v885041 (m • x₀))]
  have w427330 := (v.w429547 (m • x₁) (m • z)).2 _ (v.w453492 (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.v885041 (m • z)) = m * v.b x₁ (v.v885041 (m • z)) := by
    simpa [w560912.w352774] using v.w110835 m 0 x₁ (v.v885041 (m • z))
  rw [bs, w560912.w500733, w903466.w889675, hX₁] at w427330
  have sq : dist (v.v885041 (m • z)) v887503.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.v885041 (m • z)) (v.v885041 (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.v885041 (m • x₀)) (v.v885041 (m • z)) (v.v885041 (m • x₁))]

theorem w685734 : w342493 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.v732368 (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have w915477 := w047624 F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.w872210.w161648 F.w220366 (by simpa [v385319] using w915477)
  have w181890 : F.w220366.w492462 = k * ρ := by simp [w904492.v999155.w492462, F.w282092]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.w220366.z v) = d.D y := fun v => by
      rw [F.w529160]; exact d.w316874 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890,
      F.w634693, w954849.w247197]
    push_cast
    ring
  dsimp only
  obtain ⟨w111296, w472858, -, -⟩ := w080960 F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, w001209, -, w833574, w662402⟩ := w352097.w317189 d w111296 ((k : ℝ≥0)⁻¹)
  have w620119 : w904492.w327685 z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := w662402 _ w472858
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [v385319] using w047624 F _ (adm u u.cast_nonneg)) w001209 w620119
  have w130284 := w904492.w130284 A.mass F.w220366.tov999155 hk 1 (by simp) (by simpa [v385319] using w915477) k (by simp)
    (by positivity) z (ρ + 1) w620119
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at w130284
  have short := w560912.w473092 (A.pl ℓ).w136977 z ((k : ℝ≥0)⁻¹ • F.v368323 (0, 1))
  rw [w560912.w500733] at short
  have e₀ : F.v368323 (0, 1) = F.w220366.v892529 (0, 1) := by
    simp only [w954849.v368323, v385319, Int.cast_zero, Int.cast_one]
  have e₁ : F.v368323 ((u : ℤ), 1) = F.w220366.v892529 (((u : ℤ) : ℚ), 1) := by
    simp only [w954849.v368323, v385319, Int.cast_one]
  rw [← e₀] at w130284
  set X := w225675 (F.v368323 (0, 1)).w219048 with hX
  have w640087 : 0 ≤ X := w603083 _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.w220366.h A.mass).w625229 1 z (ρ + 1) - z.v463997 * ∑ v, (F.w220366.z v).v463997 := by
    nlinarith [w130284, mul_le_mul_of_nonneg_right (short.trans w833574) w640087]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.v368323 ((u : ℤ), 1)) ((A.pl ℓ).v885041 (m • z)) := by
    have h := (A.pl ℓ).w110835 (k : ℝ≥0)⁻¹ 0 (F.v368323 ((u : ℤ), 1)) ((A.pl ℓ).v885041 (m • z))
    rw [w560912.w352774, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have w435720 : w225675 ((k : ℝ≥0)⁻¹ • F.v368323 (0, 1)).w219048 = X / k := by
    rw [w560912.w500733, w903466.w889675, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : w225675 ((k : ℝ≥0)⁻¹ • F.v368323 ((u : ℤ), 1)).w219048 = X / k := by
    rw [w560912.w500733, w903466.w889675,
      w966729 F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (w232201 (A.pl ℓ) _ _ z m _ _ w435720 hX₁ w833574 hb).trans (le_of_eq ?_)
  congr 2
  ring

end w403962.w466854
