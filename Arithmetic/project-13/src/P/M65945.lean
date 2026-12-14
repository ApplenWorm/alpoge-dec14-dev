import P.M87777

open scoped NNReal
open Filter Topology
noncomputable section
namespace w439130.E.v307400
open w357961 w903466 v767560

private theorem w112090 {L : Type*} [w694147 L] (u w : w560912 L) : u.w219048 ⊞₂ w.w219048 =
    (u ⊞₂ w).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

theorem w157686 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (w133564 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (w055743 : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (w621878 : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have w595136 : 0 < N := by linarith
  have w846707 : 0 ≤ 1 / N := by positivity
  have w038255 : 1 / N ≤ 1 := by rw [div_le_one w595136]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have w785565 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have w102636 : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have w750152 : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ w102636 w785565 2
  have w158765 : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ w055743 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left w158765 hs
    have h2 := mul_le_mul_of_nonneg_left hb2 w846707
    have h3 := mul_le_mul_of_nonneg_left w750152 (mul_nonneg w846707 hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w569390 (y : w560912 𝔏) (n n' : v.T.tow738040.X) : |v.b y n - v.b y n'| ≤
    w225675 y.w219048 * dist n n' :=
  (v.w453492 y y).2.2.1.w520789 n n'

theorem w458089 (x Θ : w560912 𝔏) : dist (v.v885041 (x ⊞₂ Θ)) (v.v885041 x) ≤ w225675 Θ.w219048 := by
  refine ((v.w453492 _ _).1).trans_eq ?_
  rw [← w112090, dist_comm, w809199]

theorem w186247 (x Θ T : w560912 𝔏) :
    v.b T (v.v885041 x) + w530770 T.w219048 Θ.w219048 - w225675 T.w219048 * √(2 * (v.b Θ (v.v885041 x) - w530770 x.w219048 Θ.w219048)) ≤
      v.b T (v.v885041 (x ⊞₂ Θ)) := by
  set r := w225675 Θ.w219048 with w125413
  set c := v.b Θ (v.v885041 x) - w530770 x.w219048 Θ.w219048
  have hc : 0 ≤ c := by
    have := (v.w429547 Θ x).1
    rw [w044525] at this
    linarith
  have w404670 : 0 ≤ w225675 T.w219048 := dist_nonneg
  have hsq : 0 ≤ w225675 T.w219048 * √(2 * c) := mul_nonneg w404670 (Real.sqrt_nonneg _)
  have w254759 := w458089 v x Θ
  have w683678 := w569390 v T (v.v885041 (x ⊞₂ Θ)) (v.v885041 x)
  have w022291 := w248048 T.w219048 Θ.w219048
  rw [← w125413] at w254759 w022291
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at w254759 w022291
    have h0 : dist (v.v885041 (x ⊞₂ Θ)) (v.v885041 x) = 0 := le_antisymm w254759 dist_nonneg
    rw [h0, mul_zero] at w683678
    rw [mul_zero] at w022291
    have := abs_le.1 w683678
    have := abs_le.1 w022291
    linarith
  set K := v.b T (v.v885041 x) - w530770 T.w219048 x.w219048
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.v885041 x) + w530770 T.w219048 Θ.w219048 - w225675 T.w219048 * √(2 * c) - K / N ≤ v.b T (v.v885041 (x ⊞₂ Θ)) := by
    intro N hN w133564
    have w595136 : (0 : ℝ) < N := by linarith
    set p₀ := v.v885041 x
    set p₁ := v.v885041 (x ⊞₂ Θ)
    set w069785 := v.v885041 (x ⊞₂ (N : ℝ≥0) • Θ)
    have w057931 : (x ⊞₂ (N : ℝ≥0) • Θ).w219048 = x.w219048 ⊞₂ (N : ℝ≥0) • Θ.w219048 := by
      rw [← w112090, w560912.w500733]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one w595136]; exact hN⟩
    set m := w281695 p₀ w069785 (1 / N)
    have w425033 : dist p₁ w069785 ≤ (N - 1) * r := by
      refine ((v.w453492 _ _).1).trans ?_
      rw [w057931, ← w112090]
      refine (w933315 _ _ _ _).trans ?_
      have w617739 : dist Θ.w219048 ((N : ℝ≥0) • Θ.w219048) = w225675 Θ.w219048 * ((N : ℝ) - 1) := by
        have h := w520121 Θ.w219048 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, w617739, mul_comm]
    have w854617 : w530770 Θ.w219048 x.w219048 + N * r ^ 2 ≤ v.b Θ w069785 := by
      refine le_trans ?_ (v.w429547 Θ _).1
      rw [w057931]
      refine le_trans ?_ (w828581 _ _ _)
      rw [w659468, w206583, NNReal.coe_natCast]
    have w459418 : N * r ^ 2 - c ≤ r * dist p₀ w069785 := by
      have := abs_le.1 (w569390 v Θ w069785 p₀)
      rw [w044525] at w854617
      rw [dist_comm]
      linarith
    have cn := w773463 p₀ w069785 p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine w157686 hr hc hN w133564 dist_nonneg ?_ dist_nonneg w425033 w459418 cn
      exact w254759
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have w075877 := v.w144505 T p₀ w069785 (1 / N) ht
    have w665134 : w530770 T.w219048 x.w219048 + N * w530770 T.w219048 Θ.w219048 ≤ v.b T w069785 := by
      refine le_trans ?_ (v.w429547 T _).1
      rw [w057931]
      refine le_trans ?_ (w828581 _ _ _)
      rw [w659468, NNReal.coe_natCast]
    have hlip := abs_le.1 (w569390 v T m p₁)
    have w459353 : w225675 T.w219048 * dist m p₁ ≤ w225675 T.w219048 * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' w404670
    have w132161 : 1 / N * (w530770 T.w219048 x.w219048 + N * w530770 T.w219048 Θ.w219048) ≤ 1 / N * v.b T w069785 :=
      mul_le_mul_of_nonneg_left w665134 ht.1
    have e1 : 1 / N * (w530770 T.w219048 x.w219048 + N * w530770 T.w219048 Θ.w219048) =
        w530770 T.w219048 x.w219048 / N + w530770 T.w219048 Θ.w219048 := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - w530770 T.w219048 x.w219048 / N := by
      simp only [K]; ring
    rw [e1] at w132161
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.v885041 x) + w530770 T.w219048 Θ.w219048 - w225675 T.w219048 * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.v885041 x) + w530770 T.w219048 Θ.w219048 - w225675 T.w219048 * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end w877358

theorem w146799 : w979360 := fun A q x Θ T => w186247 (A.pl q) x Θ T

end w439130.E.v307400
