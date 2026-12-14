import P.M31327

namespace w439130.v240138.w650600
open w563048.V IsLocalRing Polynomial w150982 w814978

theorem v105279 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (q P : Ideal S) [q.IsPrime]
    [P.IsPrime] (le : q ≤ P) [IsIntegrallyClosed (R ⧸ q.under R)] (n : Ideal R) [n.IsPrime] (h1 : q.under R ≤ n)
    (h2 : n ≤ P.under R) : ∃ r : Ideal S, r.IsPrime ∧ q ≤ r ∧ r ≤ P ∧ r.under R = n := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  have := Ideal.isPrime_map_quotientMk_of_isPrime h1
  obtain ⟨r, w190416, _, o⟩ := (P.map (Ideal.Quotient.mk q)).exists_ideal_le_liesOver_of_le
    (p := n.map (Ideal.Quotient.mk (q.under R))) (q := (P.map (Ideal.Quotient.mk q)).under _)
    (Ideal.map_le_iff_le_comap.2 fun g hg => Ideal.mem_map_of_mem (Ideal.Quotient.mk q) (h2 hg))
  refine ⟨r.comap (Ideal.Quotient.mk q), inferInstance, Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _),
    (Ideal.comap_mono w190416).trans (Ideal.comap_map_mk le).le, ?_⟩
  rw [← Ideal.comap_map_mk h1, o.over]
  rfl

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {φ : L}

theorem w713358 (g : W[X]) : aeval φ (g.map W.subtype) ∈ w163803 W.toSubring φ := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, coeff_map]
  exact mul_mem (w264471 (g.coeff i).2) (pow_mem w433468 _)

variable (W φ) in
noncomputable def ev : W[X] →+* w163803 W.toSubring φ :=
  ((aeval φ : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom W.subtype)).codRestrict _ w713358

theorem w311163 (g : W[X]) : (ev W φ g : L) = aeval φ (g.map W.subtype) := rfl

theorem w194685 (c : W) : (ev W φ (C c) : L) = algebraMap K L c := by simp [w311163]

theorem w695311 : (ev W φ X : L) = φ := by simp [w311163]

theorem w298573 : (ev W φ).IsIntegral := fun b => by
  obtain ⟨p, pm, w322294⟩ := w832222.1 b.2
  have : gen W.toSubring {φ} ≤ ((Subring.subtype _).comp (ev W φ)).range :=
    w199476.2 ⟨fun a ha => ⟨C ⟨a, ha⟩, w194685 _⟩, Set.singleton_subset_iff.2 ⟨X, w695311⟩⟩
  obtain ⟨q, e, -, w693447⟩ := lifts_and_natDegree_eq_and_monic (f := (Subring.subtype _).comp (ev W φ))
    ((lifts_iff_coeff_lifts _).2 fun n => by rw [coeff_map]; exact this (p.coeff n).2) (pm.map (algebraMap _ L))
  refine ⟨q, w693447, Subtype.ext ((hom_eval₂ q (ev W φ) (Subring.subtype _) b).trans ?_)⟩
  rw [← eval_map, e, eval_map]
  exact w322294

theorem w290733 (V : v005280 L W) (w575652 : φ ∈ V.V) (tr : Transcendental K φ)
    (h : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a))
    (hp : ∀ p : K[X], aeval φ p ∈ V.V → ∀ n, p.coeff n ∈ W) (g : W[X]) :
    ∃ c : W, C c ∣ g ∧ V.V.valuation (ev W φ g) = V.V.valuation (ev W φ (C c)) := by
  rcases eq_or_ne g 0 with rfl | w586492
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨a, ha⟩ := h (ev W φ g)
  have w841399 : a ∈ W := (V.above a).1 ((V.V.valuation_le_one_iff _).1
    (ha ▸ (V.V.valuation_le_one_iff _).2 (w528226 V.above w575652 (ev W φ g).2)))
  have a0 : a ≠ 0 := fun e => tr ⟨g.map W.subtype, (Polynomial.map_ne_zero_iff W.subtype_injective).2 w586492,
    by simpa [e, w311163] using ha⟩
  refine ⟨⟨a, w841399⟩, (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_, by rw [w194685, ha]⟩
  have := hp (g.map W.subtype * C a⁻¹) (by
    rw [map_mul, aeval_C, map_inv₀, ← div_eq_mul_inv, w347846 _ (by simpa using a0), ← ha, w311163]) i
  rw [coeff_mul_C, coeff_map] at this
  exact ⟨⟨_, this⟩, Subtype.ext (by
    change _ = a * ((g.coeff i : K) * a⁻¹)
    field_simp)⟩

def v903378 (hU : w652623 W U) (h : φ ∈ U) : Ideal (w163803 W.toSubring φ) :=
  (maximalIdeal U).comap ((w163803 W.toSubring φ).subtype.codRestrict U fun y => w528226 hU h y.2)

instance (hU : w652623 W U) (h : φ ∈ U) : (v903378 hU h).IsPrime := Ideal.comap_isPrime _ _

theorem w148108 {hU : w652623 W U} {h : φ ∈ U} {y} : y ∈ v903378 hU h ↔ U.valuation y < 1 := U.valuation_lt_one_iff _

variable (U) in
def small {T : ValuationSubring L} (hT : w652623 W T) (h : φ ∈ T) : Ideal (w163803 W.toSubring φ) where
  carrier := {y | ∀ s ∈ den W U φ, T.valuation y < T.valuation s}
  zero_mem' s hs := by
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    simpa [zero_lt_iff] using s0
  add_mem' a b s hs := T.valuation.map_add_lt (a s hs) (b s hs)
  smul_mem' c y a s hs := by
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' ((T.valuation_le_one_iff _).2 (w528226 hT h c.2))).trans_lt (a s hs)

instance {T : ValuationSubring L} (hT : w652623 W T) (h : φ ∈ T) : (small U hT h).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun c => (c 1 (one_mem _)).false, fun {x y} c => ?_⟩
  by_contra! d
  obtain ⟨s, hs⟩ := not_forall.1 d.1
  obtain ⟨t, ht⟩ := not_forall.1 d.2
  rw [Classical.not_imp, not_lt] at hs ht
  have := c _ (mul_mem hs.1 ht.1)
  rw [Subring.coe_mul, map_mul, map_mul] at this
  exact this.not_ge (mul_le_mul' hs.2 ht.2)

theorem w493493 (z : w364395) (hU : w652623 W U) (hφ : φ ∈ U) (V : v005280 L W) (w575652 : w492574 K V.V φ)
    (G : ∀ g : W[X], ∃ c : W, C c ∣ g ∧ V.V.valuation (ev W φ g) = V.V.valuation (ev W φ (C c))) :
    ∃ T ∈ w037300 W φ, v807956 W φ U ≤ T.V.toSubring ∧ ∀ t ∈ den W T.V φ, ∃ s ∈ den W U φ,
      V.V.valuation s ≤ V.V.valuation t := by
  let _ := (ev W φ).toAlgebra
  have : Algebra.IsIntegral W[X] (w163803 W.toSubring φ) := ⟨w298573⟩
  set q := small U V.above w575652.1
  let p : Ideal W := (q.under W[X]).comap C
  have e : p.map C = q.under W[X] := le_antisymm Ideal.map_comap_le fun g hg => by
    obtain ⟨c, d, hc⟩ := G g
    exact Ideal.mem_of_dvd _ d (Ideal.mem_map_of_mem _ fun s hs => hc.ge.trans_lt (hg s hs))
  have : ValuationRing (W ⧸ p) := Function.Surjective.valuationRing _ Ideal.Quotient.mk_surjective
  have : IsIntegrallyClosed (W[X] ⧸ q.under W[X]) :=
    .of_equiv (p.polynomialQuotientEquivQuotientPolynomial.trans (Ideal.quotEquivOfEq e))
  have ne : ∀ {T : ValuationSubring L} (hT : w652623 W T) (h : φ ∈ T) (y : w163803 W.toSubring φ),
      ¬ T.valuation y < 1 → (y : L) ∈ den W T φ := fun {T} hT h y hy =>
    ⟨y.2, ((T.valuation_le_one_iff _).2 (w528226 hT h y.2)).not_lt_iff_eq.1 hy⟩
  obtain ⟨r, _, w343542, w190416, o⟩ := v105279 q (v903378 hU hφ)
    (fun y hy => w148108.2 (by_contra fun c => (hy _ (ne hU hφ y c)).false)) ((v903378 V.above w575652.1).under W[X])
    (Ideal.comap_mono fun y hy => w148108.2 (by simpa using hy 1 (one_mem _))) fun g hg => by
      obtain ⟨c, d, hc⟩ := G g
      refine Ideal.mem_of_dvd _ d ((w148108 (hU := hU) (h := hφ)).2 ?_)
      have := hc.ge.trans_lt ((w148108 (hU := V.above) (h := w575652.1)).1 hg)
      rwa [w194685, w314917 V.above, ← w314917 hU, ← w194685 (φ := φ)] at this
  obtain ⟨T, le, ψ, h1, h2⟩ := (z L).1 (w163803 W.toSubring φ) (AlgebraicClosure r.ResidueField)
    ((algebraMap r.ResidueField _).comp (algebraMap _ _))
  have hr : ∀ y : w163803 W.toSubring φ, T.valuation y < 1 ↔ y ∈ r := fun y => by
    rw [← h2 ⟨y, le y.2⟩, h1, RingHom.comp_apply, _root_.map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  have hg : ∀ g, T.valuation (ev W φ g) < 1 ↔ V.V.valuation (ev W φ g) < 1 := fun g =>
    (hr _).trans ((SetLike.ext_iff.1 o g).trans (w148108 (hU := V.above) (h := w575652.1)))
  have hT : w652623 W T := fun a => ⟨fun ha => by_contra fun c => by
    have := hg (C ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left c⟩)
    rw [w194685, w504071, w504071, map_inv₀, inv_inv, V.above] at this
    exact (this.2 (.inr c)).elim (fun z => c (by simp_all)) fun n => n ha, fun ha => le (w264471 ha)⟩
  have w068038 : φ ∈ T := le w433468
  have w377402 : w492574 K T φ := by_contra fun c => by
    obtain ⟨a, ha, l⟩ := w409602 hT w068038 c
    have := hg (X - C ⟨a, ha⟩)
    rw [map_sub, AddSubgroupClass.coe_sub, w695311, w194685] at this
    exact (w575652.2 a).not_gt (this.1 l)
  refine ⟨⟨T, hT, φ, w377402⟩, w377402, by_contra fun c => ?_, fun t ht => by_contra fun c => ?_⟩
  · obtain ⟨s, hs, l⟩ := w876982 hφ le c
    exact (w148108.1 (w190416 ((hr ⟨s, hs.1⟩).1 l))).ne hs.2
  · exact ((hr ⟨t, ht.1⟩).2 (w343542 fun s hs => not_le.1 fun l => c ⟨s, hs, l⟩)).ne ht.2

end w439130.v240138.w650600
