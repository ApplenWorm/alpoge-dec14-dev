import P.M47192
import P.M66986
import P.M12167
import P.M20969

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.v211053
open v746865 w541206 w541206.v476208

private theorem w670927 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def v005097 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [w752861, w670927]
    by_cases h : n = 0 <;> simp [h]


private theorem w387456 (w814691 : w589792) {R : Type} [CommRing R] {g : ℕ} {C : w569116 R g}
    (hC : C.v225906) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    ∃ s : Finset ℕ, (∀ l ∈ s, l ∉ C.w658876) ∧ y = ∑ l ∈ s, y.coeff (-(l : ℤ)) • C.f l := by
  have hfin := ((w814691 R g C hC).1 y).1 hy
  refine ⟨(Finset.range ((-y.order).toNat + 1)).filter (· ∉ C.w658876), fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
  refine hfin.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro l hl
  rw [Function.mem_support] at hl
  rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
  refine ⟨?_, fun hg => hl (by rw [hC.zero l hg, smul_zero])⟩
  by_contra h
  apply hl
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]

private theorem w698752 {F L : Type} [Field F] [Field L] [Algebra F L] (f : F⸨X⸩) :
    (v005097 F L f).order = f.order ∧ (v005097 F L f).leadingCoeff = algebraMap F L f.leadingCoeff := by
  have hc : ∀ n, (v005097 F L f).coeff n = algebraMap F L (f.coeff n) := fun n => rfl
  by_cases hf : f = 0
  · subst hf
    simp
  have w713276 : (v005097 F L f).coeff f.order ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 (fun h => hf (HahnSeries.coeff_order_eq_zero.1 h))
  have w472461 : (v005097 F L f).order = f.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero w713276) ?_
    by_contra h
    have hm : v005097 F L f ≠ 0 := fun h0 => w713276 (by rw [h0, HahnSeries.coeff_zero])
    exact hm (HahnSeries.coeff_order_eq_zero.1
      (by rw [hc, HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge h), map_zero]))
  refine ⟨w472461, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w472461, hc]

private theorem w615304 {R : Type} [CommRing R] {g : ℕ} {C : w569116 R g} (hC : C.v225906) {G : Finset ℕ}
    (hG : C.w658876 = G) (s : Finset {l : ℕ // l ∉ G}) (c : {l : ℕ // l ∉ G} → R) {i : {l : ℕ // l ∉ G}}
    (hi : i ∈ s) : (∑ l ∈ s, c l • C.f l.1).coeff (-(i.1 : ℤ)) = c i := by
  have hg : ∀ l : {l : ℕ // l ∉ G}, l.1 ∉ C.w658876 := fun l h => l.2 (hG ▸ h)
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · rw [HahnSeries.coeff_smul, hC.w730648 i.1 (hg i) i.1 (hg i)]
    simp
  · intro l _ hl
    rw [HahnSeries.coeff_smul, hC.w730648 l.1 (hg l) i.1 (hg i),
      ite_eq_right_iff.2 (fun h => absurd (Subtype.ext h.symm) hl)]
    simp
  · intro h
    exact absurd hi h

theorem w369331 : w770645 := by
  intro cells w903181 ext F L _ _ _ _ _ g A A' j w v ι μ O B hg hj hA w573381 hB
  obtain ⟨E, w960514, w120792, w950536⟩ := v232362.w787936 cells hg hA hB
  obtain ⟨⟨hμ, w275112, hdisc⟩, hO, hBi, w477261, w387345⟩ := hB
  have hvw : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1 := fun x => ((w903181.2.2.1 F L).2.2 w v w573381 x).1
  obtain ⟨C, w553929, hCe, hCA⟩ := (cells.w930249.w811665 F g A).1 hA.2.1 hA.2.2
  obtain ⟨-, hlift⟩ := (ext F L A).2 A' j hj
  have hφc : ∀ c : F, ((v005097 F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) (algebraMap F A c) =
      algebraMap L L⸨X⸩ (algebraMap F L c) := by
    intro c
    change v005097 F L (ι (algebraMap F A c)) = _
    rw [AlgHom.commutes, AlgHom.commutes, w670927, w670927]
    rfl
  obtain ⟨ι', hι'⟩ := hlift L⸨X⸩ ((v005097 F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) hφc
  have w399207 : ∀ f, ι' (j f) = v005097 F L (ι f) := hι'
  replace hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L) := hι'
  have w813863 := w192118.w299548 w553929 hCe hCA cells.w930249.w814691 hj w275112 hι'
  have w869168 : Function.Injective ι' := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (w813863 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ ((map_ne_zero _).2 hμ))
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have w337739 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (w275112 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have w587636 : ∀ (c : L) (x : A'), ι' (c • x) = c • ι' x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, w075639]
  have w867660 : ∀ (c : F) (x : A), ι (c • x) = c • ι x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, w075639]
  have hms : ∀ (c : F) (y : F⸨X⸩), v005097 F L (c • y) = algebraMap F L c • v005097 F L y := by
    intro c y
    ext n
    change algebraMap F L ((c • y).coeff n) = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have w132949 : ∀ l, E.f l ∈ ι.range := fun l => w120792 ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  choose b hb using fun l => (AlgHom.mem_range ι).1 (w132949 l)
  have w224255 : ∀ l, b l ∈ B := fun l => (hBi _).2 (fun n => by rw [hb l]; exact w950536 l n)
  have w145403 := ((cells.w930249.w814691 F g E w960514).2.2.2.2.2.1 L (algebraMap F L)).1
  have w084468 : ∀ l, (E.map (algebraMap F L)).f l = ι' (j (b l)) := fun l => by rw [hι', hb l]; rfl
  have hrange : ∀ y : A', ι' y ∈ (E.map (algebraMap F L)).ring := by
    intro y
    have hy : y ∈ Submodule.span L (Set.range j) := hj.2 ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : ι a ∈ E.ring := w120792 ▸ AlgHom.mem_range_self ι a
      obtain ⟨s, -, hs⟩ := w387456 cells.w930249.w814691 w960514 ha
      rw [w399207, hs, map_sum]
      refine Subalgebra.sum_mem _ fun l _ => ?_
      rw [hms]
      exact w806388 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [w587636]; exact w806388 _ c hx
  have w695678 : ∀ x ∈ B, ∀ n, v ((ι' (j x)).coeff n) ≤ 1 := fun x hx n => by
    rw [hι']
    exact (hvw _).2 ((hBi x).1 hx n)
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  let O' : Subring L :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, map_mul]; exact hm1 _ _ ha (AbsoluteValue.nonneg _ b) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (NumberField.FinitePlace.add_le v a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have w480449 : ∀ (c : O') (x : A'), c • x = (c : L) • x := fun c x => rfl
  let w175482 : Submodule O' A' := Submodule.span O' (j '' B)
  have w313712 : (1 : A') ∈ w175482 := Submodule.subset_span ⟨1, B.one_mem, map_one j⟩
  have hmul : ∀ x y : A', x ∈ w175482 → y ∈ w175482 → x * y ∈ w175482 := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * c, B.mul_mem ha hc, map_mul j a c⟩
  let B' : Subalgebra O' A' := w175482.toSubalgebra w313712 hmul
  have hiff : ∀ f : A', f ∈ w175482 ↔ ∀ n, v ((ι' f).coeff n) ≤ 1 := by
    intro f
    constructor
    · intro hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact w695678 a ha
      | zero => intro n; simp
      | add x y _ _ hx hy =>
        intro n
        rw [map_add, HahnSeries.coeff_add]
        exact (NumberField.FinitePlace.add_le v _ _).trans (max_le (hx n) (hy n))
      | smul c x _ hx =>
        intro n
        rw [w480449, w587636, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
        exact hm1 _ _ c.2 (AbsoluteValue.nonneg _ _) (hx n)
    · intro hf
      obtain ⟨s, -, hs⟩ := w387456 cells.w930249.w814691 w145403 (hrange f)
      have hmem : ∑ l ∈ s, (⟨(ι' f).coeff (-(l : ℤ)), hf _⟩ : O') • j (b l) ∈ w175482 :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b l, w224255 l, rfl⟩)
      convert hmem using 1
      apply w869168
      refine hs.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w480449, w587636, ← w084468]
  refine ⟨ι', O', B', ⟨⟨(map_ne_zero _).2 hμ, w813863, ?_⟩, fun a => Iff.rfl, hiff, ?_, ?_⟩, rfl⟩
  · intro k hk
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hdisc k hk
    refine ⟨v005097 F L f, ?_, (w698752 f).1.trans hfo, ?_, fun n => (hvw _).2 (hfw n)⟩
    · clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨j a, w399207 a⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [hms]; exact Submodule.smul_mem _ _ hx
    · rw [(w698752 f).2, hfl, map_one]
  · rw [eq_top_iff, ← hj.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span F (B : Set A) := w477261 ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (show j x ∈ w175482 from Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have he : j (c • x) = algebraMap F L c • j x := by
        apply w869168
        rw [w399207, w867660, hms, w587636, w399207]
      rw [he]
      exact Submodule.smul_mem _ _ hx
  ·
    let ρ : O →+* O' :=
      { toFun := fun x => ⟨algebraMap F L x, (hvw x).2 ((hO x).1 x.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    let _ : Algebra O O' := ρ.toAlgebra
    let _ : Algebra O B' := ((algebraMap O' B').comp ρ).toAlgebra
    have : IsScalarTower O O' B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hjc : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
      intro c
      apply w869168
      rw [w399207, ι'.commutes]
      exact hφc c
    let bv : {l : ℕ // l ∉ E.w658876} → B := fun l => ⟨b l.1, w224255 l.1⟩
    have w439142 : ∀ (s : Finset {l : ℕ // l ∉ E.w658876}) (c : {l : ℕ // l ∉ E.w658876} → O),
        ι ((∑ l ∈ s, c l • bv l : B) : A) = ∑ l ∈ s, (c l : F) • E.f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← w867660]
      rfl
    have w521748 : LinearIndependent O bv := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B => (ι (x : A)).coeff (-(i.1 : ℤ))) hc
      simp only [w439142] at h
      rw [w615304 w960514 rfl s _ hi] at h
      exact Subtype.ext (by simpa using h)
    have hbs : ⊤ ≤ Submodule.span O (Set.range bv) := by
      rintro x -
      have hx : ι x.1 ∈ E.ring := w120792 ▸ AlgHom.mem_range_self ι x.1
      obtain ⟨s, hsg, hs⟩ := w387456 cells.w930249.w814691 w960514 hx
      have hmem : ∑ l ∈ s.attach, (⟨(ι x.1).coeff (-(l.1 : ℤ)), (hO _).2 ((hBi x.1).1 x.2 _)⟩ : O) •
          bv ⟨l.1, hsg l.1 l.2⟩ ∈ Submodule.span O (Set.range bv) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      convert hmem using 1
      apply Subtype.ext
      apply w337739
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      conv_lhs => rw [hs]
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← w867660]
      rfl
    let φ : B →ₐ[O] B' :=
      { toFun := fun x => ⟨j x, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun x y => Subtype.ext (map_mul j _ _)
        map_zero' := Subtype.ext (map_zero j)
        map_add' := fun x y => Subtype.ext (map_add j _ _)
        commutes' := fun r => by
          apply Subtype.ext
          change j (algebraMap O A r) = algebraMap L A' (algebraMap F L r)
          rw [IsScalarTower.algebraMap_apply O F A]
          exact hjc r }
    have w571481 : ∀ (s : Finset {l : ℕ // l ∉ E.w658876}) (c : {l : ℕ // l ∉ E.w658876} → O'),
        ι' ((∑ l ∈ s, c l • φ (bv l) : B') : A') = ∑ l ∈ s, (c l : L) • (E.map (algebraMap F L)).f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [w084468, ← w587636]
      rfl
    have hli : LinearIndependent O' (φ ∘ Basis.mk w521748 hbs) := by
      rw [Basis.coe_mk, linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B' => (ι' (x : A')).coeff (-(i.1 : ℤ))) hc
      simp only [Function.comp_apply, w571481] at h
      erw [w615304 w145403 rfl s (fun l => (c l : L)) hi] at h
      exact Subtype.ext (by simpa using h)
    have w217862 : Submodule.span O' (Set.range (φ ∘ Basis.mk w521748 hbs)) = ⊤ := by
      rw [Basis.coe_mk, eq_top_iff]
      rintro y -
      have hy : (y : A') ∈ w175482 := y.2
      have hle : w175482 ≤ (Submodule.span O' (Set.range (φ ∘ bv))).map (B'.val.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have w398641 : ∀ z ∈ Submodule.span O (Set.range bv), φ z ∈ Submodule.span O (Set.range (φ ∘ bv)) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨i, rfl⟩ := hz
            exact Submodule.subset_span ⟨i, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add z z' _ _ hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
          | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
        exact ⟨φ ⟨x, hx⟩, Submodule.span_subset_span O O' _ (w398641 _ (hbs Submodule.mem_top)), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle hy
      rw [show y = z from Subtype.ext hzy.symm]
      exact hz
    exact w832700.w603838 (Basis.mk w521748 hbs) φ hli w217862

end w439130.w705092.w494574.v211053
