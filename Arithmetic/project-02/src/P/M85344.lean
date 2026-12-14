import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w016991 {k : Type} [Field k] (x : k⸨X⸩) :
    0 ≤ x.orderTop ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hn) h)
  · intro h
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx)
      rw [← hg]
      have : 0 ≤ g := by
        by_contra hlt
        exact HahnSeries.coeff_orderTop_ne hg.symm (h g (not_le.mp hlt))
      exact_mod_cast this

theorem w980024 {k : Type} [Field k] (x : k⸨X⸩) (hx : 0 ≤ x.orderTop) :
    0 ≤ (LaurentSeries.derivative k x).orderTop := by
  rw [w016991] at hx ⊢
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp only [Nat.cast_one]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hx _ h, smul_zero]
  · rw [h]
    have h0 : Ring.choose (0 : ℤ) 1 = 0 := Ring.choose_zero_succ ℤ 0
    simp [h0]

theorem w990917 {k : Type} [Field k] {x y : k⸨X⸩} (hx : 0 ≤ x.orderTop)
    (hy : 0 ≤ y.orderTop) : 0 ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul]
  exact add_nonneg hx hy

def w413858 {k K : Type} [Field k] [Field K] [Algebra k K]
    (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  carrier := {y | 0 ≤ (j y).orderTop}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
    exact w990917 ha hb
  one_mem' := by simp [HahnSeries.orderTop_one]
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq, map_neg, HahnSeries.orderTop_neg] at ha ⊢
    exact ha
  mem_or_inv_mem' := fun y => by
    show 0 ≤ (j y).orderTop ∨ 0 ≤ (j y⁻¹).orderTop
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hx : j y ≠ 0 := (map_ne_zero j).mpr hy
    have hx' : j y⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hy)
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx)
    obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx')
    have hm := HahnSeries.orderTop_mul (j y) (j y⁻¹)
    rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.orderTop_one, ← hg, ← hh] at hm
    have hgh : g + h = 0 := by exact_mod_cast hm.symm
    rw [← hg, ← hh]
    rcases le_total 0 g with h1 | h1
    · left; exact_mod_cast h1
    · right; exact_mod_cast (show 0 ≤ h by omega)

theorem w549129 {k : Type} [Field k] (A : Subalgebra k k⸨X⸩) {α β : k⸨X⸩}
    (hα : α ∈ A) (hβ : β ∈ A) : α * LaurentSeries.derivative k β ∈ Submodule.span A
      (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) := by
  have h : LaurentSeries.derivative k β =
      ∏ i : Fin 1, LaurentSeries.derivative k ((fun _ => (⟨β, hβ⟩ : A)) i).1 := by simp
  rw [h]
  exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span ⟨_, rfl⟩)

theorem w674979 {K : Type} [Field K] (B : Subring K) [IsDedekindDomain B]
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

theorem w394015 : w169707 := by
  intro b k K _ _ _ _ g j hgen ht η hη
  have e := b.tow900437
  obtain ⟨w109557, hD0⟩ := b.leibniz k
  refine ⟨?_, ?_⟩
  · have hk : ∀ a, algebraMap k K a ∈ w413858 j := fun a => by
      show 0 ≤ (j (algebraMap k K a)).orderTop
      rw [w016991, AlgHom.commutes]
      intro n hn
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]
    have h := hη (w413858 j) hk
    clear hη
    have hN : 0 ≤ η.orderTop := by
      induction h using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, u, hu, rfl⟩ := hx
        exact w990917 ha (w980024 _ hu)
      | zero => simp
      | add x y _ _ hx hy => exact le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_add
      | neg x _ hx => rwa [HahnSeries.orderTop_neg]
    exact (w016991 η).mp hN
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
  obtain ⟨O, w868228, w699123⟩ := w674979 B hfr m
  have w387345 : ∀ (s : B) {z : k⸨X⸩}, z ∈ S → j s * z ∈ S := fun s z hz =>
    S.smul_mem (⟨j s, hBA s s.2⟩ : A) hz
  have hloc : ∀ ζ ∈ AddSubgroup.closure {m' | ∃ a ∈ O, ∃ u ∈ O,
      m' = j a * LaurentSeries.derivative k (j u)}, ∃ s : B, s ∈ m.primeCompl ∧ j s * ζ ∈ S := by
    intro ζ hζ
    induction hζ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, u, hu, rfl⟩ := hx
      obtain ⟨w537118, hsa, w239411⟩ := w699123 a ha
      obtain ⟨w592866, w905690, huB⟩ := w699123 u hu
      refine ⟨w537118 * w592866 ^ 2, mul_mem hsa (pow_mem w905690 2), ?_⟩
      have w575570 : LaurentSeries.derivative k (j u * j w592866) =
          j u * LaurentSeries.derivative k (j w592866) + j w592866 * LaurentSeries.derivative k (j u) := by
        rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
      have key : j ((w537118 * w592866 ^ 2 : B) : K) * (j a * LaurentSeries.derivative k (j u)) =
          j (a * w537118) * j w592866 * LaurentSeries.derivative k (j (u * w592866)) -
            j (a * w537118) * j (u * w592866) * LaurentSeries.derivative k (j w592866) := by
        simp only [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, w575570]
        ring
      rw [key]
      refine S.sub_mem ?_ ?_ <;> apply w549129 <;>
        repeat (first | apply Subalgebra.mul_mem)
      all_goals first | exact hBA _ (SetLike.coe_mem _) | exact hBA _ ‹_›
    | zero => exact ⟨1, m.primeCompl.one_mem, by rw [mul_zero]; exact S.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨s1, hs1, h1⟩ := hx
      obtain ⟨s2, w344415, h2⟩ := hy
      refine ⟨s1 * s2, mul_mem hs1 w344415, ?_⟩
      have : j ((s1 * s2 : B) : K) * (x + y) = j s2 * (j s1 * x) + j s1 * (j s2 * y) := by
        simp only [Subring.coe_mul, map_mul]
        ring
      rw [this]
      exact S.add_mem (w387345 s2 h1) (w387345 s1 h2)
    | neg x _ hx =>
      obtain ⟨s, hs, h⟩ := hx
      exact ⟨s, hs, by rw [mul_neg]; exact S.neg_mem h⟩
  obtain ⟨s, hs, hsS⟩ := hloc η (hη O fun a => w868228 (hk a))
  exact hs (hIm (show s ∈ I from hsS))

end w439130.w705092.w113691
