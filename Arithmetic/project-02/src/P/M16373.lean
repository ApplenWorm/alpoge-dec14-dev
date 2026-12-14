import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w603724 {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem w225492 {k : Type} [Field k] (p : k[X]) (a : k) :
    PowerSeries.constantCoeff (aeval (PowerSeries.C a + PowerSeries.X) p) = p.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

theorem w299307 {k K : Type} [Field k] [Field K] [Algebra k K] (p : k[X]) (x y : K)
    (a b : k) (j : K →ₐ[k] k⸨X⸩) (h : w115927 j x y a b) :
    (∀ n < 0, (j (aeval x p / y)).coeff n = 0) ∧ (j (aeval x p / y)).coeff 0 = p.eval a / b := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set w := (j y).powerSeriesPart with hw
  have hwy : HahnSeries.ofPowerSeries ℤ k w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have hpx : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k (aeval (PowerSeries.C a + PowerSeries.X) p) := by
    rw [← Polynomial.aeval_algHom_apply, hxs]
    generalize PowerSeries.C a + PowerSeries.X = q0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, map_mul, map_pow]
      congr 1
  have hb' : PowerSeries.constantCoeff w ≠ 0 := hw0 ▸ hb
  have w985724 : j (aeval x p / y) = HahnSeries.ofPowerSeries ℤ k
      (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) := by
    rw [map_div₀, hpx, map_mul, div_eq_mul_inv]
    congr 1
    rw [← hwy]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hb', map_one]
  refine ⟨fun n hn => w985724 ▸ w603724 _ n hn, ?_⟩
  rw [w985724]
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    hw0, w225492, div_eq_mul_inv]

theorem w752358 {k : Type} [Field k] (w109557 : Derivation k k⸨X⸩ k⸨X⸩)
    (hD0 : ∀ f, w109557 f = LaurentSeries.derivative k f) (a : k) :
    LaurentSeries.derivative k (algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  rw [← hD0, map_add, w109557.map_algebraMap, zero_add, hD0]
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : n + 1 ≠ 1 := by omega
    simp [h1, hn, HahnSeries.coeff_one]

theorem w899223 {k : Type} [Field k] (A : Subalgebra k k⸨X⸩) {α β : k⸨X⸩} (hα : α ∈ A)
    (hβ : β ∈ A) : α * LaurentSeries.derivative k β ∈ Submodule.span A
      (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) := by
  have h : LaurentSeries.derivative k β =
      ∏ i : Fin 1, LaurentSeries.derivative k ((fun _ => (⟨β, hβ⟩ : A)) i).1 := by simp
  rw [h]
  exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span ⟨_, rfl⟩)

theorem w506312 {K : Type} [Field K] (B : Subring K) [IsDedekindDomain B]
    (hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) (m : Ideal B) [m.IsMaximal] :
    ∃ O : ValuationSubring K, B ≤ O.toSubring ∧ ∀ f ∈ O, ∃ s : B, s ∉ m ∧ f * s ∈ B := by
  by_cases hm : m = ⊥
  · refine ⟨⊤, fun _ _ => trivial, fun f _ => ?_⟩
    obtain ⟨c, hc, hc0, hcf⟩ := hfr f
    refine ⟨⟨c, hc⟩, ?_, by rwa [mul_comm]⟩
    rw [hm, Ideal.mem_bot]
    intro h
    exact hc0 (congrArg Subtype.val h)
  · set L := (LocalSubring.ofPrime B m).toSubring
    have : IsDiscreteValuationRing L :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hm L
    have : IsFractionRing L K := by
      refine IsFractionRing.of_field L K fun z => ?_
      obtain ⟨c, hc, hc0, hcz⟩ := hfr z
      refine ⟨⟨c * z, LocalSubring.le_ofPrime B m hcz⟩, ⟨c, LocalSubring.le_ofPrime B m hc⟩, ?_⟩
      change z = c * z / c
      field_simp
    let O : ValuationSubring K :=
      { toSubring := L
        mem_or_inv_mem' := fun f => (ValuationRing.isInteger_or_isInteger L f).imp
          (fun ⟨y, hy⟩ => hy ▸ y.2) (fun ⟨y, hy⟩ => hy ▸ y.2) }
    refine ⟨O, LocalSubring.le_ofPrime B m, fun f hf => ?_⟩
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective m.primeCompl (⟨f, hf⟩ : L)
    have hs := IsLocalization.mk'_spec L r s
    simp only at h
    rw [h] at hs
    have hs' : f * ((s : B) : K) = (r : K) := congrArg Subtype.val hs
    exact ⟨s, s.2, hs' ▸ r.2⟩

theorem w281801 : w299108 := by
  intro e w918528 rev res k K _ _ _ _ g G p x y a b j hG hH hgen w552858 hp
  obtain ⟨w109557, hD0⟩ := w918528 k
  have w819663 := w299307 p x y a b j w552858
  refine ⟨⟨w819663.1, ?_⟩, w819663.2⟩
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, w552858.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨φ, w213379, w273160⟩ := e.w370232 k K g j hgen ht
  have w566483 : φ ∉ (algebraMap k K).range := by
    rintro ⟨c, rfl⟩
    rw [AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.order_C] at w273160
    exact lt_irrefl _ w273160
  obtain ⟨w592256, hfd, -⟩ := hgen.2 φ w566483
  obtain ⟨-, w673464, w762077, -⟩ := e.closure k K φ w592256 hfd
  set B : Subring K := (integralClosure (Algebra.adjoin k {φ}) K).toSubring with w332491
  have : IsDedekindDomain B := w673464
  have w777230 : ∀ f ∈ B, w096939 j f := by
    intro f hf P hk hP
    have w653643 : φ ∈ P := w213379 P hk hP
    have hsub : ∀ r ∈ Algebra.adjoin k {φ}, r ∈ P := by
      intro r hr
      refine Algebra.adjoin_induction (fun z hz => ?_) (fun c => hk c)
        (fun _ _ _ _ h1 h2 => P.add_mem _ _ h1 h2) (fun _ _ _ _ h1 h2 => P.mul_mem _ _ h1 h2) hr
      rw [Set.mem_singleton_iff.mp hz]
      exact w653643
    obtain ⟨q, hqm, w221290⟩ := (hf : IsIntegral (Algebra.adjoin k {φ}) f)
    let ι := (algebraMap (Algebra.adjoin k {φ}) K).codRestrict P.toSubring fun r => hsub r.1 r.2
    have hcomp : (algebraMap P K).comp ι = algebraMap (Algebra.adjoin k {φ}) K :=
      RingHom.ext fun _ => rfl
    have hint : IsIntegral P f :=
      ⟨q.map ι, hqm.map ι, by rw [Polynomial.eval₂_map, hcomp]; exact w221290⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hw]
    exact w.2
  have hBA : ∀ f ∈ B, j f ∈ w801563 j := fun f hf =>
    ((e.w160900 k K g j hgen ht).1 (j f)).2 ⟨f, w777230 f hf, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ B := fun c =>
    (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K (algebraMap k _ c)))
  have hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B := by
    intro f
    obtain ⟨c, hc, hc0, hcf⟩ := w762077 f
    exact ⟨c, (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K ⟨c, hc⟩)), hc0, hcf⟩
  set A := w801563 j
  set S := Submodule.span A
    (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) with hS
  set η := j (aeval x p / y) with hη
  let I : Ideal B :=
    { carrier := {c | j c * η ∈ S}
      add_mem' := fun {c d} hc hd => by
        simp only [Set.mem_ofPred_eq, Subring.coe_add, map_add, add_mul] at hc hd ⊢
        exact S.add_mem hc hd
      zero_mem' := by simp
      smul_mem' := fun c d hd => by
        show j ((c * d : B) : K) * η ∈ S
        rw [Subring.coe_mul, map_mul, mul_assoc]
        exact S.smul_mem (⟨j c, hBA c c.2⟩ : A) hd }
  suffices h1 : (1 : B) ∈ I by
    have w860464 : j ((1 : B) : K) * η ∈ S := h1
    simpa using w860464
  by_contra h1
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).mpr h1)
  obtain ⟨O, w868228, w699123⟩ := w506312 B hfr m
  have w387345 : ∀ (c : k) (w : k⸨X⸩), algebraMap k k⸨X⸩ c * w = c • w := by
    intro c w
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
  let _ : Module K k⸨X⸩ := Module.compHom k⸨X⸩ j.toRingHom
  have : IsScalarTower k K k⸨X⸩ := ⟨fun c f z => by
    show j (c • f) * z = c • (j f * z)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, w387345]⟩
  let D : Derivation k K k⸨X⸩ := Derivation.mk' (w109557.toLinearMap.comp j.toLinearMap)
    fun f h => by
      show w109557 (j (f * h)) = j f * w109557 (j h) + j h * w109557 (j f)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hD : ∀ f, D f = LaurentSeries.derivative k (j f) := fun f => by rw [← hD0]; rfl
  have w225853 : ∀ H : k[X], H.Separable → w405588 (1 : k) H := by
    intro H hH
    obtain ⟨u, v, huv⟩ := hH
    exact Ideal.mem_span_pair.mpr ⟨u, v, by rw [huv, map_one]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply w552858.2.2.2
    rw [← w552858.2.2.1, map_zero, HahnSeries.coeff_zero]
  obtain ⟨α, hα, β, hβ, u, hu, v, w573381, -, -, heq⟩ := res k K k⸨X⸩ D O g G p 1 x y
    (fun c => w868228 (hk c)) hG.2.2.1.le hp (w225853 G hG.2.1) (w225853 _ (rev k K g G hG).1) hy0 hH.2.1
  have heq' : η = j α * LaurentSeries.derivative k (j u) +
      j β * LaurentSeries.derivative k (j v) := by
    have h2 : j (algebraMap k K 1 * aeval x p / y) * D x = j α * D u + j β * D v := heq
    rw [hD, hD, hD, w552858.1, w752358 w109557 hD0, map_one, one_mul, mul_one] at h2
    exact h2
  obtain ⟨w537118, hsa, w962674⟩ := w699123 α hα
  obtain ⟨w582664, w718680, w850534⟩ := w699123 β hβ
  obtain ⟨w592866, w905690, huB⟩ := w699123 u hu
  obtain ⟨w743629, w401429, w847921⟩ := w699123 v w573381
  have hc : w537118 * w582664 * w592866 ^ 2 * w743629 ^ 2 ∈ m.primeCompl :=
    mul_mem (mul_mem (mul_mem hsa w718680) (pow_mem w905690 2)) (pow_mem w401429 2)
  apply hc
  apply hIm
  show j ((w537118 * w582664 * w592866 ^ 2 * w743629 ^ 2 : B) : K) * η ∈ S
  have w575570 : LaurentSeries.derivative k (j u * j w592866) =
      j u * LaurentSeries.derivative k (j w592866) + j w592866 * LaurentSeries.derivative k (j u) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have w675665 : LaurentSeries.derivative k (j v * j w743629) =
      j v * LaurentSeries.derivative k (j w743629) + j w743629 * LaurentSeries.derivative k (j v) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have key : j ((w537118 * w582664 * w592866 ^ 2 * w743629 ^ 2 : B) : K) * η =
      j w582664 * j w743629 ^ 2 * j (α * w537118) * j w592866 * LaurentSeries.derivative k (j (u * w592866)) -
        j w582664 * j w743629 ^ 2 * j (α * w537118) * j (u * w592866) * LaurentSeries.derivative k (j w592866) +
      (j w537118 * j w592866 ^ 2 * j (β * w582664) * j w743629 * LaurentSeries.derivative k (j (v * w743629)) -
        j w537118 * j w592866 ^ 2 * j (β * w582664) * j (v * w743629) * LaurentSeries.derivative k (j w743629)) := by
    rw [heq']
    simp only [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, w575570, w675665]
    ring
  rw [key]
  refine S.add_mem (S.sub_mem ?_ ?_) (S.sub_mem ?_ ?_) <;> apply w899223 <;>
    repeat (first | apply Subalgebra.mul_mem | apply pow_mem)
  all_goals first | exact hBA _ (SetLike.coe_mem _) | exact hBA _ ‹_› |
    exact pow_mem (hBA _ (SetLike.coe_mem _)) 2

end w439130.w705092.w113691
