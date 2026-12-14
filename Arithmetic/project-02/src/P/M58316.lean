import P.M90662

noncomputable section

namespace w439130.w705092.w897473

open NumberField Height Module Polynomial
open v746865
open w439130.w705092.v746865

theorem w474424 {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    w503341 (fun i => (α i - b) / a) v = w503341 α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold w503341
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem w505296 : w728411 := by
  intro w758293 w572634 w967377 hCB w571516 w764786 w001722 F E _ _ _ _ _ d m f α hd w424745 hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos w424745 (by omega)
  have w063662 : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective w063662 (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have w029106 : f ≠ 0 := hfm.ne_zero
  have hroots : w905247 f α := by
    unfold w905247; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨w795580, hdisc⟩ := w758293 F E f d α w029106 hroots
  have w014420 : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨w351976, w926297⟩ := w571516 F m f hfm (w795580 ▸ w424745) w014420
  obtain ⟨w052411, -⟩ := w967377 F E d f α w029106 hroots hinj
  have w009395 := hCB E d α hd hinj
  have w592256 := (w572634.2.2.1 F E).2.2
  have w036682 : ∀ w ∈ {w | ¬ w966096 f w} \ {w | ¬ w354212 m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ v834982 E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (w503341 α v) / m := by
    rintro w ⟨w056385, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at w056385 hwB
    obtain ⟨a, b, t, g, ha, ht, hg, w639332, w340659⟩ := w926297 w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have w435969 : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        w795580]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        sub_comp, X_comp, C_comp]
      have hfac : ∀ i, C (ι a) * X + C (ι b) - C (α i) = C (ι a) * (X - C (β i)) := by
        intro i
        have e : ι a * β i = α i - ι b := by simp only [hβ]; field_simp
        rw [mul_sub, ← C_mul, e, C_sub]; ring
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      rw [map_div₀, map_pow, map_pow]; field_simp
    have w327122 : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [w435969, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      w063662 (by rw [← leadingCoeff_map_of_injective w063662, w327122, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have w886841 : w t ≤ 1 := by
      have h1 := w639332 g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have w152847 : w905247 g β := by
      unfold w905247; rw [hlc, map_pow]; exact w435969
    obtain ⟨-, w375690⟩ := w758293 F E g d β hg0 w152847
    rw [hlc, map_pow] at w375690
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne w886841 fun h1 =>
        w056385 ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact w639332 i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : w905247 (C ((t ^ m)⁻¹) * g) β := by
          unfold w905247
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, w435969, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have w713276 : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, w110546⟩ := w758293 F E _ d β w713276 hr1
        rw [hg1, map_one, one_pow, one_mul] at w110546
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          w063662 (by rw [map_mul, w110546, w375690, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at w340659
        exact w340659
    refine ⟨t, ht, hwt, fun v w573381 => ?_⟩
    have w144612 : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((w592256 w v w573381 _).1).mpr (w639332 i)
    have w139988 : w905247 (g.map ι) β := by
      unfold w905247
      rw [Algebra.algebraMap_self, Polynomial.map_id, w327122, RingHom.id_apply]; exact w435969
    obtain ⟨-, w177687⟩ := w758293 E E (g.map ι) d β (Polynomial.map_ne_zero hg0) w139988
    simp only [Algebra.algebraMap_self, RingHom.id_apply, w327122] at w177687
    have w672845 : v (g.map ι).discr = 1 := by
      rw [w177687, ← w375690]; exact ((w592256 w v w573381 _).2).mpr w340659
    have hiso := w764786 E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) w139988 w144612 w672845
    rw [w327122] at hiso
    have hαβ : w503341 α v = w503341 β v :=
      (w474424 α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have w774804 := w001722 F E ({w | ¬ w966096 f w} \ {w | ¬ w354212 m f w})
    (fun v => Real.log (w503341 α v) / m) (w052411.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (w009395.1 v)) (Nat.cast_nonneg m))
    (w009395.2.1.subset fun v w573381 => by
      rw [Function.mem_support] at w573381
      simp only [Set.mem_ofPred_eq]
      intro h; apply w573381; rw [h, Real.log_one, zero_div]) w036682
  have hsum : (∑ᶠ v, Real.log (w503341 α v) / (m : ℝ)) = w161648 α / m := by
    simp only [w161648, div_eq_mul_inv, finsum_mul]
  rw [hsum] at w774804
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : w563039 ({w | ¬ w966096 f w} \ {w | ¬ w354212 m f w}) ≤
      w161648 α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : w563039 {w | ¬ w966096 f w} =
      w563039 ({w | ¬ w966096 f w} ∩ {w | ¬ w354212 m f w}) +
      w563039 ({w | ¬ w966096 f w} \ {w | ¬ w354212 m f w}) := by
    unfold w563039; exact (finsum_mem_inter_add_sdiff _ w052411).symm
  have hAB := (w572634.1 F ({w | ¬ w966096 f w} ∩ {w | ¬ w354212 m f w}) _).2 w351976
    Set.inter_subset_right
  linarith

end w439130.w705092.w897473
