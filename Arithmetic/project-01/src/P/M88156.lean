module
public import P.M22568

public section

namespace w387988

open Real WeierstrassCurve

private lemma w804070 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have w911673 : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, w911673] at this
  linarith

private lemma w531475 (W : WeierstrassCurve ℤ) : 0 < (w445573 W : ℝ) := by
  unfold w445573 w537826
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma w605454 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [w019674, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma w799677 (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma w562598 (hG : w713410) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ≤ C * (w445573 W : ℝ) ^ (6 + δ) ∧
      (|W.Δ| : ℝ) ≤ C * (w445573 W : ℝ) ^ (6 + δ) := by
  obtain ⟨C, hC⟩ := hG δ hδ
  refine ⟨max C 1, by positivity, fun W hΔ hW => ?_⟩
  have h := hC W hΔ hW
  have hN := (Real.rpow_pos_of_pos (w531475 W) (6 + δ)).le
  have hle : C * (w445573 W : ℝ) ^ (6 + δ) ≤ max C 1 * (w445573 W : ℝ) ^ (6 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  push_cast at h ⊢
  exact ⟨(le_max_left _ _).trans (h.trans hle),
    ((le_max_right _ _).trans h).trans hle⟩

private lemma w665378 {S C N δ : ℝ} (hS : 0 < S) (hC : 0 < C) (hN : 0 < N)
    (h : S ≤ C * N ^ (6 + 12 * δ)) :
    C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) ≤ S ^ (-(1 / 12 : ℝ)) := by
  have e : C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) =
      (C * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    congr 2
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hS h (by norm_num)

private lemma w739393 (hA : w001507) (hG : w713410) : w692505 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := w562598 hG (by positivity : 0 < 12 * δ)
  refine ⟨log C / 12, fun W hΔ hW => ?_⟩
  have w871604 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (w804070 W hΔ)
  have w516347 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have w035544 := hA _ w516347
  rw [w605454] at w035544
  have hN := w531475 W
  have w800715 : 0 < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos w871604 _
  have w463900 : log (((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      log (w019722 (W.map (Int.castRingHom ℂ))) := Real.log_le_log w800715 w035544
  rw [Real.log_rpow w871604] at w463900
  have w702144 := Real.log_le_log w871604 (hS W hΔ hW).1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at w702144
  unfold w217776
  nlinarith

private lemma w123068 (hR : w516861) (hP : w023566) (hG : w713410) :
    w903032 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := w562598 hG (by positivity : 0 < 12 * δ)
  refine ⟨(1 / 3) * C ^ (-(1 / 12 : ℝ)), by positivity, fun W hΔ hW => ?_⟩
  have w871604 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (w804070 W hΔ)
  have key := w665378 w871604 hC (w531475 W) (hS W hΔ hW).1
  have hpos : 0 ≤ C ^ (-(1 / 12 : ℝ)) * (w445573 W : ℝ) ^ (-(1 / 2 + δ)) := by positivity
  constructor
  · have w844863 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ w844863
    rw [w799677] at h
    nlinarith
  · intro L hL ω hω w038838
    have h := hP _ L hL ω hω w038838
    rw [w605454] at h
    nlinarith

private lemma w905228 (hD : w878810) (hG : w713410) : w616340 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := w562598 hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D, hD'⟩ := hD (δ / 7) (by positivity)
  refine ⟨max D 0 * C ^ (δ / 7), fun W hΔ hW => ?_⟩
  have hn : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [← Nat.card_divisors hn]
  have hN := w531475 W
  have h1 := hD' W.Δ.natAbs
  have hcast : ((W.Δ.natAbs : ℕ) : ℝ) = |(W.Δ : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h7 : |(W.Δ : ℝ)| ≤ C * (w445573 W : ℝ) ^ (7 : ℕ) := by
    have := (hS W hΔ hW).2
    norm_num at this
    exact this
  have w462571 : ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) ≤ C ^ (δ / 7) * (w445573 W : ℝ) ^ δ := by
    rw [hcast]
    calc |(W.Δ : ℝ)| ^ (δ / 7) ≤ (C * (w445573 W : ℝ) ^ (7 : ℕ)) ^ (δ / 7) :=
          Real.rpow_le_rpow (abs_nonneg _) h7 (by positivity)
      _ = C ^ (δ / 7) * (w445573 W : ℝ) ^ δ := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          congr 2
          push_cast
          ring
  have hnn : 0 ≤ ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := by positivity
  calc ((W.Δ.natAbs.divisors.card : ℕ) : ℝ) ≤ D * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := h1
    _ ≤ max D 0 * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max D 0 * (C ^ (δ / 7) * (w445573 W : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left w462571 (le_max_right _ _)
    _ = max D 0 * C ^ (δ / 7) * (w445573 W : ℝ) ^ δ := by ring

theorem w079115 : w545954 := fun hA hR hP hD hG =>
  ⟨w739393 hA hG, w123068 hR hP hG, w905228 hD hG⟩

end w387988
