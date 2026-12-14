import P.M30599

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996.w517778

open w439130.w705092 w439130.w705092.w541206 w439130.w705092.w494574

private theorem w485700 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset ?_
  intro l hl
  have h : y.coeff (-(l : ℤ)) ≠ 0 := fun h => hl (by simp [h])
  have := HahnSeries.order_le_of_coeff_ne_zero h
  simp only [Set.mem_Iic]
  omega

private theorem w541129 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    v080867 p (c • y) = c * v080867 p y := by
  unfold v080867
  rw [mul_finsum' _ _ (w485700 p y)]
  congr 1
  ext l
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem w871297 {R : Type} [CommRing R] {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 μ Φ)
    {y : R⸨X⸩} (hy : y ≠ 0) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ ^ y.order : Rˣ) * y.leadingCoeff := by
  obtain ⟨w800715, hlead⟩ := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have w713276 : (Φ y).coeff y.order ≠ 0 := by
    rw [hlead]
    intro h
    exact hy (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h))
  have w412930 : Φ y ≠ 0 := fun h => w713276 (by rw [h, HahnSeries.coeff_zero])
  have w472461 : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero w713276) ?_
    by_contra h
    exact w412930 (HahnSeries.coeff_order_eq_zero.1 (w800715 _ (lt_of_not_ge h)))
  refine ⟨w472461, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w472461, hlead]

private theorem w726409 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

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

private theorem w099094 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Function.Injective (v005097 R S) := by
  intro y z hyz
  ext n
  apply h
  have := congrArg (fun s : S⸨X⸩ => s.coeff n) hyz
  exact this

theorem w341273 (w436464 : w900437) (w158682 : w953830) {F : Type} [Field F]
    [NumberField F] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (hg : 0 < g)
    (hA : w742906 g A) (C : w569116 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.v225906) (hΦ : w575226 1 Φ)
    (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) (p : Fin n → ℕ → F) (hp : ∀ i, w884527 C (p i))
    (w333295 : ∀ i (a : A), χ i a = v080867 (p i) (Φ a)) (w : NumberField.FinitePlace F)
    (hw : w188439 g χ w.1) : w967867 (⟨C, p⟩ : v296206 F g n) w := by
  have w930249 := w436464.cells.w930249
  obtain ⟨-, w472461, w473837⟩ := hA
  obtain ⟨ι, μ, O, B, ⟨hμ, w275112, w295639⟩, hO, hB, w477261, w223572, w794466⟩ := hw
  have w555954 : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (w726409 w a)
  have : IsDiscreteValuationRing O := w555954 ▸ inferInstance
  have : IsFractionRing O F := w555954 ▸ inferInstance
  have w337739 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (w275112 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have w888108 : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(w275112 a).1]
    exact w472461 a.1 a.2
  have w521501 : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← w473837]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(w275112 _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(w275112 a).1]
      exact h a.1 a.2
  obtain ⟨C', w411446, -, w015240⟩ := (w930249.w811665 F g ι.range).1 w888108 w521501
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have w867660 : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, w075639]
  have w869534 : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have w690994 : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, w371391 j y ∧
      v804745 (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := w295639 j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact w806388 _ c hy
    refine ⟨f, w015240 ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := w477261 ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using w869534 y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, w350689, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ w350689 (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ w350689 (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, w350689, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, w350689, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [w867660, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ w350689 (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [w867660, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have w269974 : ∀ h < 2 * g, ∃ a ≠ (0 : F), v804745 (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := w015240 ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, w675665, w054985, -⟩ := w436464.cells.model O F g C' hg w411446 w690994 w269974
  have w070822 := (w930249.w814691 O g D w675665).2.2.2.2.2.1 F (algebraMap O F)
  have w354342 := (w930249.w814691 F g (D.map (algebraMap O F)) w070822.1).1
  let φ₁ : B →ₐ[O] F⸨X⸩ :=
    { (ι : A →+* F⸨X⸩).comp (B.val : B →+* A) with
      commutes' := fun r => by
        change ι (algebraMap O A r) = algebraMap O F⸨X⸩ r
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes, w670927,
          w670927]
        rfl }
  let T : Subalgebra O F⸨X⸩ := Algebra.adjoin O (Set.range (D.map (algebraMap O F)).f)
  have w275937 : ∀ (c : O) (s : F⸨X⸩), s ∈ T → (c : F) • s ∈ T := by
    intro c s hs
    have he : algebraMap F F⸨X⸩ (c : F) = algebraMap O F⸨X⸩ c := by
      rw [w752861, w670927]
      rfl
    rw [w075639, he]
    exact T.mul_mem (T.algebraMap_mem c) hs
  have hφ₂ : ((v005097 O F).comp D.ring.val).range = T := by
    rw [AlgHom.range_comp, Subalgebra.range_val, w569116.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hφ₁ : φ₁.range = T := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      change ι b.1 ∈ T
      have hz : ι b.1 ∈ (D.map (algebraMap O F)).ring := by
        rw [w054985, w015240]
        exact AlgHom.mem_range_self ι b.1
      rw [(w354342 _).1 hz]
      refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) (fun l => ?_)
      exact w275937 ⟨_, (hO _).2 ((hB b.1).1 b.2 _)⟩ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨l, rfl⟩
      have hz : (D.map (algebraMap O F)).f l ∈ ι.range := by
        rw [← w015240, ← w054985]
        exact Algebra.subset_adjoin ⟨l, rfl⟩
      obtain ⟨a, ha⟩ := (AlgHom.mem_range ι).1 hz
      have w239411 : a ∈ B := by
        refine (hB a).2 (fun n => ?_)
        rw [ha]
        exact (hO _).1 ((D.f l).coeff n).2
      exact ⟨⟨a, w239411⟩, ha⟩
  have h₁ : Function.Injective φ₁ := fun x y h => Subtype.ext (w337739 h)
  have h₂ : Function.Injective ((v005097 O F).comp D.ring.val) :=
    (w099094 (IsFractionRing.injective O F)).comp Subtype.val_injective
  let e : B ≃ₐ[O] D.ring := (AlgEquiv.ofInjective φ₁ h₁).trans
    ((Subalgebra.equivOfEq _ _ (hφ₁.trans hφ₂.symm)).trans (AlgEquiv.ofInjective _ h₂).symm)
  have he : ∀ b : B, v005097 O F (e b).1 = ι b.1 := by
    intro b
    have h := AlgEquiv.ofInjective_apply _ h₂ (e b)
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have w223482 : Algebra.Smooth O D.ring := Algebra.Smooth.of_equiv e
  let κ : C.ring →ₐ[F] A :=
    AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have hκ : ∀ x : C.ring, Φ (κ x : F⸨X⸩) = x := fun x => by simp [κ]
  let μ' : Fˣ := Units.mk0 μ hμ
  obtain ⟨Ψ, hΨ, w989930⟩ := (w436464.cells.w793905 F g C μ' hC).2.2 (ι.comp κ) (fun f => by
    by_cases ha : (κ f : F⸨X⸩) = 0
    · have hf : (f : F⸨X⸩) = 0 := by rw [← hκ f, ha, map_zero]
      have ha' : κ f = 0 := Subtype.ext ha
      simp [hf, ha']
    · obtain ⟨ho, hl⟩ := w871297 hΦ ha
      change (ι (κ f)).order = _ ∧ (ι (κ f)).leadingCoeff = _
      rw [← hκ f, ho, hl, (w275112 _).1, (w275112 _).2]
      simp [μ'])
  have hCD : C.v463352 (D.map O.subtype) μ' Ψ := by
    refine ⟨hΨ, ?_⟩
    change C.ring.map (Ψ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map (algebraMap O F)).ring
    rw [w054985, w015240]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
      exact ⟨κ ⟨x, hx⟩, w989930 ⟨x, hx⟩⟩
    · intro hz
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hz
      have hxa : Φ a.1 ∈ C.ring := by
        rw [← hCA]
        exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
      refine Subalgebra.mem_map.2 ⟨Φ a.1, hxa, ?_⟩
      have w372949 : κ ⟨Φ a.1, hxa⟩ = a := Subtype.ext (by simp [κ])
      rw [AlgEquiv.coe_toAlgHom, ← w989930 ⟨_, hxa⟩, AlgHom.comp_apply, w372949]
  let w425340 : Fin n → B →ₐ[O] O := fun i =>
    { toFun := fun b => ⟨χ i b.1, (hO _).2 ((w794466 i).1 b.1 b.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by
        change χ i (algebraMap O A r) = (r : F)
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes]
        rfl) }
  choose q hq hqv using fun i => (w158682 O g D w675665).1 ((w425340 i).comp (e.symm : D.ring →ₐ[O] B))
  have w713750 : ∀ i (b : B), ((v080867 (q i) (e b).1 : O) : F) = χ i b.1 := fun i b => by
    rw [← hqv i (e b)]
    simp [w425340]
  have w107972 : ∀ i (a : A), v080867 (O.subtype ∘ q i) (ι a) = χ i a := by
    intro i a
    obtain ⟨c, hc0, -, hc⟩ := hint a
    have w536415 : c • a ∈ B := (hB _).2 (fun m => by rw [w867660]; exact hc m)
    have h1 : v080867 (O.subtype ∘ q i) ((e ⟨c • a, w536415⟩).1.map O.subtype) =
        O.subtype (v080867 (q i) (e ⟨c • a, w536415⟩).1) :=
      (((w158682 O g D w675665).2 (q i) (hq i)).2.2.2.2.1 F O.subtype).2 _
    have h2 : (e ⟨c • a, w536415⟩).1.map O.subtype = c • ι a := by
      rw [← w867660]
      exact he ⟨c • a, w536415⟩
    rw [h2, w541129, Subring.coe_subtype, w713750, map_smul, smul_eq_mul] at h1
    exact mul_left_cancel₀ hc0 h1
  refine ⟨O, ⟨D, q⟩, μ', Ψ, hO, ⟨w675665, hq⟩, ?_, hCD, fun i j => ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(w436464.cells.w279647 g).2 O D w675665 w223482 L ρ, fun i j hij => ?_⟩,
      fun _ => ⟨(), by simp⟩⟩
    by_contra w713276
    obtain ⟨f, hfB, hf1⟩ := (w794466 i).2 j (fun h => w713276 h.symm)
    set x := e ⟨f, hfB⟩
    have hu : IsUnit (v080867 (q i) x.1 - v080867 (q j) x.1) := by
      have hd : ((v080867 (q i) x.1 - v080867 (q j) x.1 : O) : F) = χ i f - χ j f := by
        rw [AddSubgroupClass.coe_sub, w713750, w713750]
      have w579870 : χ i f - χ j f ≠ 0 := fun h => by rw [h, map_zero] at hf1; exact zero_ne_one hf1
      refine isUnit_iff_exists_inv.2 ⟨⟨(χ i f - χ j f)⁻¹, (hO _).2 (by rw [map_inv₀, hf1, inv_one])⟩,
        Subtype.ext ?_⟩
      rw [MulMemClass.coe_mul, hd]
      exact mul_inv_cancel₀ w579870
    have hρ : ∀ k, ρ (v080867 (q k) x.1) = v080867 (ρ ∘ q k) (x.1.map ρ) := fun k =>
      ((((w158682 O g D w675665).2 (q k) (hq k)).2.2.2.2.1 L ρ).2 x.1).symm
    have heq : ρ (v080867 (q i) x.1 - v080867 (q j) x.1) = 0 := by
      rw [map_sub, hρ, hρ, sub_eq_zero]
      exact congrArg (fun r => v080867 r (x.1.map ρ)) hij
    exact (hu.map ρ).ne_zero heq
  · have hj : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    change p i j = v080867 (O.subtype ∘ q i) (Ψ (C.f j))
    rw [← w989930 ⟨_, hj⟩, AlgHom.comp_apply, w107972, w333295, hκ, ((w158682 F g C hC).2 (p i) (hp i)).2.1 j]


end w439130.w705092.w494574.w911996.w517778
