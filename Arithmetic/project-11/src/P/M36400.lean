import P.M39105
import P.M91713
import P.M86631
import P.M26334

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

private theorem w355829 {Ω : Type} [Field Ω] [Algebra w340002 Ω] [w563048.V.w523590 w340002 Ω] {t : Ω}
    (ht : Transcendental w340002 t) (v : w563048.V.v921748 w340002 Ω) (w573381 : 0 ≤ v.v121985 t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : w563048.V.v921748 w340002 Ω, 0 ≤ P.v121985 t → 0 ≤ P.v121985 T := by
  classical
  set E : w563048.V.w385141 w340002 Ω := (2 * w563048.V.w236986 w340002 Ω + 1) • (w563048.V.w269440 w340002 t)⁻ with w903910
  have w076856 : ∀ P : w563048.V.v921748 w340002 Ω, 0 ≤ P.v121985 t → E P = 0 := fun P hP => by
    have h1 : (w563048.V.w269440 w340002 t)⁻ P = (w563048.V.w269440 w340002 t P)⁻ := rfl
    rw [w903910, Finsupp.smul_apply, h1, w563048.V.w042603, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (w563048.V.w236986 w340002 Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := w563048.V.w674317 (k := w340002) ht
    have : FiniteDimensional w340002⟮t⟯ Ω := w563048.V.w275895 ht
    have h2 : 0 < finrank w340002⟮t⟯ Ω := finrank_pos
    rw [w903910, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := w403962.v882245.w344039 hE v v
  have h3 := (w563048.V.w456616 E v).2
  have hnle : ¬ w563048.V.w169090 (E - w563048.V.v749107 v) ≤ w563048.V.w169090 (E - w563048.V.v749107 v - w563048.V.v749107 v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [w563048.V.v750528] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [w563048.V.w893083 hT hT', Finsupp.sub_apply, w076856 v w573381, Finsupp.single_eq_same]
    rfl
  · have w756927 : T ∈ w563048.V.w169090 E :=
      w563048.V.w916034 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := w563048.V.w459524.1 w756927 P
    rw [w076856 P hP, WithZero.exp_zero] at this
    exact (w563048.V.v921748.w866371 P T).2 this

theorem w495891 : w970938 := by
  intro K _ _ δ Λ M i Ω _ _ w321856 y v b e hgen w257393 w441559
  classical
  have : w563048.V.w523590 w340002 Ω := ⟨⟨w321856.t, w321856.transcendental, w321856.finite⟩⟩
  have : FiniteDimensional w340002⟮w321856.t⟯ Ω := w321856.finite
  have ht : w403962.v882245.w903725 w340002 w321856.t := ⟨w321856.transcendental, inferInstance⟩
  let w : w563048.V.v921748 w340002 Ω := v
  set ψ : 𝓞 K →+* w340002 := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : w340002[X][X] →+* Ω := eval₂RingHom (aeval w321856.t).toRingHom y with w000881
  have w639332 : (aeval w321856.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap w340002 Ω).comp i).comp (algebraMap (𝓞 K) K)) w321856.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have w107972 : ∀ P, v080867 ((algebraMap w340002 Ω).comp i) w321856.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [w000881, coe_eval₂RingHom, eval₂_map, w639332]
    rfl
  set w320304 : w340002[X][X] := M.g.map (mapRingHom ψ) with hgk
  set w760178 : w340002[X][X] := M.B.map (mapRingHom ψ) with w421561
  set w391773 : w340002[X] := M.Δ.map ψ with w070882
  set w363201 : Ω := aeval w321856.t w391773 with w298515
  have hgm : w320304.Monic := M.monic.map _
  have hN : w320304.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev w320304 = 0 := by rw [← w107972]; exact hgen.1
  have w887566 : ∀ q : w340002[X], ev (C q) = aeval w321856.t q := fun q => by
    rw [w000881, coe_eval₂RingHom, eval₂_C]; rfl
  have w374028 : v080867 ((algebraMap w340002 Ω).comp i) w321856.t y (.C M.Δ) = w363201 := by
    rw [w107972, Polynomial.map_C, w887566]; rfl
  have w358853 : w363201 = ev w760178 * ev (derivative w320304) := by
    obtain ⟨Q, hQ⟩ := M.w096180
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← w421561, w887566, sub_eq_zero] at this
    rw [this]
    rfl
  have w366857 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have w231711 : w391773 ≠ 0 := (Polynomial.map_ne_zero_iff w366857).2 M.ne_zero
  have w115425 : w363201 ≠ 0 := fun h => w321856.transcendental ⟨w391773, w231711, h⟩
  have w110784 : IsIntegral (Algebra.adjoin w340002 {w321856.t}) y := by
    let ρ : w340002[X] →+* Algebra.adjoin w340002 {w321856.t} :=
      (aeval (⟨w321856.t, Algebra.self_mem_adjoin_singleton w340002 w321856.t⟩ :
          Algebra.adjoin w340002 {w321856.t})).toRingHom
    refine ⟨w320304.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin w340002 {w321856.t}) Ω).comp ρ = (aeval w321856.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (w403962.v882245.v844292 ht y).1 w110784
  have hvt : w.1 w321856.t ≤ 1 := by
    have h1 : w.1 (w321856.t - algebraMap w340002 Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, w257393.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (w563048.V.w425345 w b)
  have hvy : w.1 y ≤ 1 := (w563048.V.v921748.w866371 w y).1 (hy w ((w563048.V.v921748.w866371 w _).2 hvt))
  obtain ⟨T, w933533, w159931⟩ := w355829 w321856.transcendental w
      ((w563048.V.v921748.w866371 w _).2 hvt)
  let L := w340002⟮w321856.t⟯
  let w397178 : w340002[X] →+* L := (aeval (AdjoinSimple.gen w340002 w321856.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp w397178 = (aeval w321856.t).toRingHom := RingHom.ext fun q => by
    simp [w397178, ← aeval_algebraMap_apply]
  set gt : L[X] := w320304.map w397178 with hgt
  have w835976 : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have w291879 : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective w340002
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have w159613 : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map w397178)
      (minpoly.dvd L y w835976) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, w291879,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative w320304) := by
    rw [w159613, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := w403962.v882245.w143389 ht hy hgen.2.1 T w159931
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin w340002 {w321856.t, y}, ∃ F : w340002[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [w887566, aeval_X]⟩
      · exact ⟨X, by rw [w000881, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [w887566, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨w042989, hF0⟩ := hrep _ hE
  have hP : w363201 * T = ev (w760178 * w042989) := by rw [map_mul, hF0, w358853]; ring
  have w187543 : ∀ F : w340002[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [w000881, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (w563048.V.w814209 w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : w340002[X][X], ev F ∈ Algebra.adjoin w340002 {w321856.t, y} := fun F => by
    rw [w000881, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton w340002 w321856.t)
    · exact Algebra.subset_adjoin (by simp)
  have w472461 : w.v121985 (w321856.t - algebraMap w340002 Ω b) = e := by
    rw [w563048.V.w345134 (n := -(e : ℤ)) w257393.2, neg_neg]
  have w185635 : w.v121985 T = 1 := by rw [w563048.V.w345134 w933533, neg_neg]
  have w404670 : T ≠ 0 := fun h => by simp [h, w563048.V.v921748.v121985] at w185635
  have w484094 : w391773.eval b = 0 := by
    by_contra w055743
    set w094225 := w403962.v882245.w093574 w340002 w.u with hDz
    have w289730 : w.1 w363201 = 1 := by
      have w554030 := modByMonic_add_div w391773 (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at w554030
      have hsplit : w363201 = algebraMap w340002 Ω (w391773.eval b) +
          (w321856.t - algebraMap w340002 Ω b) * aeval w321856.t (w391773 /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [w298515, ← w554030]
        simp
      have h1 : w.1 (algebraMap w340002 Ω (w391773.eval b)) = 1 := w.2.2 _ w055743
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, w257393.2]
      refine (mul_le_of_le_one_right' (w563048.V.w814209 w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have w378312 : w.1 (w094225 w321856.t) < 1 := by
      have h0 : w321856.t - algebraMap w340002 Ω b ≠ 0 := fun h => by
        have := w257393.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := w403962.v882245.w852390 w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, w472461] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have w221092 : ∀ q : w340002[X], w.1 (w094225 (aeval w321856.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (w563048.V.w814209 w hvt _)).trans_lt w378312
    have w215061 : w.1 (w094225 y) < 1 := by
      have hd := w403962.v882245.w722503 w094225 gt y
      rw [w835976, map_zero, zero_sub, ← w159613, hgy, w159613] at hd
      have hsum : w.1 (ev (derivative w320304) * w094225 y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval w321856.t (w320304.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (w320304.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (w221092 _)
      have : w.1 (w363201 * w094225 y) < 1 := by
        rw [w358853, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (w187543 _)).trans_lt hsum
      rwa [map_mul, w289730, one_mul] at this
    let S : Subalgebra w340002 Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (w094225 f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨w563048.V.w425345 w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have w001722 : Algebra.adjoin w340002 {w321856.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, w378312⟩
      · exact ⟨hvy, w215061⟩)
    have w572634 := w001722 (hmem (w760178 * w042989))
    have w715262 : w363201 ∈ S := by rw [w298515, ← w887566]; exact w001722 (hmem _)
    rw [← hP] at w572634
    have w432260 : w.1 (w094225 T) = 1 := by
      obtain ⟨h1, h2⟩ := w403962.v882245.w603569 w w404670
          (by rw [w185635, Int.cast_one]; exact one_ne_zero)
      rw [w563048.V.v921748.w719894 w h1, h2, w185635, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * w094225 w363201) < w.1 (w363201 * w094225 T) := by
      rw [map_mul, map_mul, w289730, w432260, one_mul]
      have w857782 : w.1 T ≤ 1 := by rw [w933533, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' w857782).trans_lt w715262.2
    have := w572634.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      w289730, w432260, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [v080867, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact w484094
  set W : w340002[X] := w391773 * (X - Polynomial.C b) with hW
  have w547309 : W ≠ 0 := mul_ne_zero w231711 (X_sub_C_ne_zero b)
  have w000035 : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul w231711 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : w391773.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have w448513 : aeval w321856.t W = w363201 * (w321856.t - algebraMap w340002 Ω b) := by simp [hW, w298515]
  set R := (w760178 * w042989) %ₘ w320304 with hR
  have w532039 : w320304 ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have w914978 : R.natDegree < w320304.natDegree := natDegree_modByMonic_lt _ hgm w532039
  have w642067 : ev (w760178 * w042989) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (w760178 * w042989) w320304]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range w320304.natDegree, aeval w321856.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range w320304.natDegree, aeval w321856.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval w321856.t W * h := by
    rw [w000881, coe_eval₂RingHom, eval₂_eq_sum_range' _ w914978, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have w625713 : s / w363201 = T + -((w321856.t - algebraMap w340002 Ω b) * h) := by
    have h1 : w363201 * T = s + w363201 * (w321856.t - algebraMap w340002 Ω b) * h := by rw [hP, w642067, hsplit, w448513]
    rw [div_eq_iff w115425]
    linear_combination (-1 : Ω) * h1
  have w735866 : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (w563048.V.w814209 w hvt _) (pow_le_one' hvy _)
  have w401429 : w.1 (s / w363201) = exp (-1) := by
    rw [w625713, w.1.map_add_eq_of_lt_left, w933533]
    rw [Valuation.map_neg, map_mul, show w.1 (w321856.t - _) = v.1 _ from rfl, w257393.2, w933533]
    refine (mul_le_of_le_one_right' w735866).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have w866345 : s ∈ Submodule.span w340002
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => w321856.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have w845363 : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have w795580 : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ w547309)).trans_le w000035
    rw [aeval_eq_sum_range' w795580, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, w845363⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun w340002).1 w866345
  refine ⟨c, ?_⟩
  rw [hc, w374028]
  exact w401429

end w403962.w578840
