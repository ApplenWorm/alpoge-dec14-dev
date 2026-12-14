import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w594835 : w472276 := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m w573381 hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.w762185 w687479 v fun n => w573381.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, w066881⟩ := T.w141777 w687479 K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, w079641⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have w166225 := (w079641 m φ).1 (hL _ l1)
  rw [w648733] at w066881
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (v957260 X),
    w290733 (v115716 β) (v159054 X ((φ * v809484 X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have w586492 : ∀ p, v (p.eval (Q.val X.x)) ≤ w290733 (v115716 β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly w687479 β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (w586492 _)) _
  have k := (h1 v e (fun i => (v159054 X ((φ * v809484 X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (v957260 X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (w586492 _)) t0 (by positivity)] at this
    exact (w586492 _).trans (mod_cast this)).2 w573381
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have w456038 : v N.factorial ≤ v (v957260 X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (w573381.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (v115716 β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at w066881
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ w066881) (by positivity)) w166225
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w456038 (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end w439130.w893729.v010040
