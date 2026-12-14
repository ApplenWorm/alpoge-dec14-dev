module

public import P.M54080

@[expose] public section

namespace w387988

open Real

private theorem w120797 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (w019674 (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have w289730 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : w019674 (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [w019674, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have w619423 : (864 : ℝ) ≤ w019674 (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private theorem w111505 (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ w131508 A B) (N : ℕ)
    (hN : ∀ s : Finset (w131508 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    w263570 W ≤ N := by
  unfold w263570
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private theorem w034185 (n : ℕ) :
    1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
  push_cast
  field_simp
  ring

theorem w978010 : w483264 := by
  intro C P R s t w998263 hCoeff w683739 w313618 w080107 w742125 w863199 w064394 r k n W L M f G θ
    w124573 hG hθ Q hQ
  obtain ⟨hΔ, w159613, -, hM, hf⟩ := w124573
  have hE := w998263 W hΔ w159613
  have w951016 := w313618 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := w683739 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := w742125 W hΔ w159613
  have hT : w263570 (W.baseChange ℚ) ≤ t := w111505 _ e t (w863199 A B hdisc)
  have w976298 := (w080107 (2 * n + 1) W hΔ w159613).1
  have hR := w064394 k W hΔ w159613 Q hQ
  have w463900 := w120797 W hΔ
  rw [w034185] at w951016 w976298
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have w522544 : 0 ≤ δ := by rw [hδ]; positivity
  have w646646 : 0 < M := hM
  have w931902 : (0 : ℝ) < M := by exact_mod_cast w646646
  have w128625 : (0 : ℝ) < w445573 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd w646646
  have hNM : (w445573 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd w646646 hdvd
  have w462571 : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (w445573 W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos w128625 hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add w931902]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add w931902, add_neg_cancel, Real.rpow_zero]
  have w225238 : 1 ≤ (P (2 * n + 1) : ℝ) * w822358 (W.map (Int.castRingHom ℝ)) *
      (M : ℝ) ^ (1 / 2 + δ / 2) := by
    calc (1 : ℝ) = (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) := hinv.symm
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 2) *
            ((P (2 * n + 1) : ℝ) * w822358 (W.map (Int.castRingHom ℝ))) :=
          mul_le_mul_of_nonneg_left (w462571.trans w976298) (by positivity)
      _ = _ := by ring
  have hR1 : 1 ≤ (R k : ℝ) * v292456 (W.baseChange ℚ) Q := (one_le_pow₀ w463900).trans hR
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤
      (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans w951016
  have h2 : (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * w822358 (W.map (Int.castRingHom ℝ)) *
            (M : ℝ) ^ (1 / 2 + δ / 2)) * ((R k : ℝ) * v292456 (W.baseChange ℚ) Q)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le w225238 hR1)
    _ = _ := by
        rw [hsplit]
        unfold w801238
        push_cast
        ring

end w387988
