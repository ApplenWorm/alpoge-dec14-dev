import P.M49747

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w738162.w209100.w357707
open w541206 w541206.v476208

private theorem w509202 {E : Type} [Field E] (y : E⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Set.mem_Iic]
  by_contra h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem w511546 {E : Type} [Field E] {x : E⸨X⸩} {n : ℤ} (h : x.coeff n ≠ 0)
    (hl : ∀ m < n, x.coeff m = 0) : x.order = n := by
  have hx := HahnSeries.ne_zero_of_coeff_ne_zero h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h) (not_lt.mp fun hlt => ?_)
  have h0 := hl _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h0
  exact hx (HahnSeries.leadingCoeff_eq_zero.mp h0)

private def v248192 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • u l

private theorem w921256 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • u l).Finite :=
  (w509202 y).subset fun l hl h => hl (by simp only [h, zero_smul])

private theorem w952185 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y y' : E⸨X⸩) :
    v248192 u (y + y') = v248192 u y + v248192 u y' := by
  unfold v248192
  rw [← finsum_add_distrib (w921256 u y) (w921256 u y')]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_add, add_smul]

private theorem w872667 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (c : E) (y : E⸨X⸩) :
    v248192 u (c • y) = c • v248192 u y := by
  unfold v248192
  rw [smul_finsum' c (w921256 u y)]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_smul]

private theorem w551830 {E : Type} [Field E] (u : ℕ → E⸨X⸩) : v248192 u 0 = 0 := by
  simp [v248192]

private theorem w924983 {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ l, N ≤ l → f l = 0) :
    ∑ᶠ l, f l = ∑ l ∈ Finset.range N, f l :=
  finsum_eq_sum_of_support_subset f fun l hl => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (hf l (not_lt.mp h))

private theorem w631977 {E : Type} [Field E] (y : E⸨X⸩) (l : ℕ) (hl : (-y.order).toNat < l) :
    y.coeff (-(l : ℤ)) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem w630128 {E : Type} [Field E] (u : ℕ → E⸨X⸩) (hu : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0)
    (y : E⸨X⸩) (L : ℕ) (hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0) :
    (∀ n < -(L : ℤ), (v248192 u y).coeff n = 0) ∧
      (v248192 u y).coeff (-(L : ℤ)) = y.coeff (-(L : ℤ)) * (u L).coeff (-(L : ℤ)) := by
  have hsum : v248192 u y = ∑ l ∈ Finset.range (L + 1), y.coeff (-(l : ℤ)) • u l :=
    w924983 _ _ fun l hl => by rw [hL l (by omega), zero_smul]
  rw [hsum]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [HahnSeries.coeff_smul, hu l n (by omega), smul_zero]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single L]
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
    · intro l hl w713276
      rw [Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, hu l (-(L : ℤ)) (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h

private theorem w956449 {F E : Type} [Field F] [Field E] [Algebra F E] (x y : F⸨X⸩) :
    (x * y).map (algebraMap F E) = x.map (algebraMap F E) * y.map (algebraMap F E) :=
  HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)

theorem w607226 (cells : v174840) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (hA : w060579 g A) (ι : A →ₐ[F] E⸨X⸩) (μ : Eˣ)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : E) ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    ∃ Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩, w575226 μ Φ ∧ (∀ a : A, Φ (a.1.map (algebraMap F E)) = ι a) ∧
      ∃ C : w569116 E g, C.v225906 ∧ C.ring = Algebra.adjoin E (Set.range ι) := by
  classical
  obtain ⟨C, hC, w794502, hCA⟩ := (cells.w930249.w811665 F g A).1 hA.1 hA.2
  have hbl := cells.w930249.w814691 F g C hC
  obtain ⟨w411446, -, -, w873359, -⟩ := hbl.2.2.2.2.2.1 E (algebraMap F E)
  have w393659 := cells.w930249.w814691 E g (C.map (algebraMap F E)) w411446
  have hfA : ∀ l, C.f l ∈ A := fun l => by rw [← hCA]; exact Algebra.subset_adjoin ⟨l, rfl⟩
  set ρ := algebraMap F E with hρ
  set b : ℕ → A := fun l => ⟨C.f l, hfA l⟩ with hb
  set u : ℕ → E⸨X⸩ := fun l => ι (b l) with hu
  have w443955 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C.f l).coeff n = 0 := fun l n hn => by
    have := w794502 l (n + l) (by omega)
    simpa [w569116.c] using this
  have hf_top : ∀ l ∉ C.w658876, (C.f l).coeff (-(l : ℤ)) = 1 := fun l hl => by
    simpa using hC.w730648 l hl l hl
  have w603250 : ∀ l ∉ C.w658876, (C.f l).order = -(l : ℤ) := fun l hl =>
    w511546 (by rw [hf_top l hl]; exact one_ne_zero) (w443955 l)
  have w060842 : ∀ l ∈ C.w658876, u l = 0 := fun l hl => by
    have : b l = 0 := Subtype.ext (hC.zero l hl)
    simp only [hu, this, map_zero]
  have w160006 : ∀ l ∉ C.w658876, (u l).order = -(l : ℤ) ∧ (u l).leadingCoeff = (μ : E) ^ (-(l : ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hι (b l)
    rw [show ((b l : A) : F⸨X⸩) = C.f l from rfl] at h1 h2
    have hlead : (C.f l).leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, w603250 l hl, hf_top l hl]
    refine ⟨h1.trans (w603250 l hl), ?_⟩
    rw [h2, w603250 l hl, hlead, map_one, mul_one]
  have w204685 : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0 := fun l n hn => by
    by_cases hl : l ∈ C.w658876
    · rw [w060842 l hl, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(w160006 l hl).1]; exact hn)
  have w958020 : ∀ l ∉ C.w658876, (u l).coeff (-(l : ℤ)) = (μ : E) ^ (-(l : ℤ)) := fun l hl => by
    rw [← (w160006 l hl).2, HahnSeries.leadingCoeff_eq, (w160006 l hl).1]
  have halg : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (ρ c) := fun c => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, hρ]
  have w842365 : ∀ a : A, v248192 u (a.1.map ρ) = ι a := by
    intro a
    set N := (-a.1.order).toNat + 1
    have hz : ∀ l, N ≤ l → a.1.coeff (-(l : ℤ)) = 0 := fun l hl => w631977 _ l (by omega)
    have hrep : a = ∑ l ∈ Finset.range N, a.1.coeff (-(l : ℤ)) • b l := by
      apply Subtype.ext
      have h := (hbl.1 a.1).1 (by rw [hCA]; exact a.2)
      rw [w924983 _ N fun l hl => by rw [hz l hl, zero_smul]] at h
      refine h.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
        Subalgebra.coe_mul, w075639]
      rfl
    conv_rhs => rw [hrep]
    rw [map_sum, v248192, w924983 _ N fun l hl => by simp [hz l hl]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
      map_mul, AlgHom.commutes, HahnSeries.map_coeff, w075639, halg]
  set C' := C.map ρ with hC'
  have w649911 : ∀ l, C'.f l = (C.f l).map ρ := fun l => rfl
  have w634333 : ∀ l, v248192 u (C'.f l) = u l := fun l => w842365 (b l)
  have w477261 : ∀ y ∈ C'.ring, y ∈ Submodule.span E (Set.range C'.f) := by
    intro y hy
    have h := (w393659.1 y).1 hy
    rw [w924983 _ ((-y.order).toNat + 1)
      fun l hl => by rw [w631977 y l (by omega), zero_smul]] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have w508917 : ∀ l m, v248192 u (C'.f l * C'.f m) = v248192 u (C'.f l) * v248192 u (C'.f m) := by
    intro l m
    rw [w634333, w634333, w649911, w649911, ← w956449]
    exact (w842365 (b l * b m)).trans (map_mul ι (b l) (b m))
  have w714520 : ∀ y ∈ Submodule.span E (Set.range C'.f), ∀ y' ∈ Submodule.span E (Set.range C'.f),
      v248192 u (y * y') = v248192 u y * v248192 u y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨m, rfl⟩ := hx'
        exact w508917 l m
      | zero => rw [mul_zero, w551830, mul_zero]
      | add x' y' _ _ h1 h2 => rw [mul_add, w952185, w952185, h1, h2, mul_add]
      | smul c x' _ h =>
        rw [w075639, mul_left_comm, ← w075639, ← w075639, w872667,
          w872667, h, w075639, w075639, mul_left_comm]
    | zero => intro y' _; rw [zero_mul, w551830, zero_mul]
    | add x x' _ _ h1 h2 =>
      intro y' hy'
      rw [add_mul, w952185, w952185, h1 y' hy', h2 y' hy', add_mul]
    | smul c x _ h =>
      intro y' hy'
      rw [w075639, mul_assoc, ← w075639, ← w075639, w872667, w872667,
        h y' hy', w075639, w075639, mul_assoc]
  have w751845 : (1 : F⸨X⸩).map ρ = 1 := by ext n; simp [HahnSeries.coeff_one]
  have w350954 : v248192 u 1 = 1 := by
    have h1 := w842365 1
    rw [OneMemClass.coe_one, w751845, map_one] at h1
    exact h1
  let ι' : C'.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun y => v248192 u y.1
      map_one' := w350954
      map_mul' := fun y y' => w714520 y.1 (w477261 y.1 y.2) y'.1 (w477261 y'.1 y'.2)
      map_zero' := w551830 u
      map_add' := fun y y' => w952185 u y.1 y'.1
      commutes' := fun c => by
        show v248192 u (algebraMap E E⸨X⸩ c) = algebraMap E E⸨X⸩ c
        rw [← mul_one (algebraMap E E⸨X⸩ c), ← w075639, w872667, w350954] }
  have w370429 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C'.f l).coeff n = 0 := fun l n hn => by
    rw [w649911, HahnSeries.map_coeff, w443955 l n hn, map_zero]
  have horder : ∀ y : C'.ring, (ι' y).order = y.1.order ∧
      (ι' y).leadingCoeff = (μ : E) ^ y.1.order * y.1.leadingCoeff := by
    rintro ⟨y, hy⟩
    show (v248192 u y).order = y.order ∧ (v248192 u y).leadingCoeff = (μ : E) ^ y.order * y.leadingCoeff
    by_cases hy0 : y = 0
    · subst hy0
      simp [w551830]
    have hrep : v248192 C'.f y = y := ((w393659.1 y).1 hy).symm
    have w472461 : y.order ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      apply hy0
      rw [← hrep, v248192]
      refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
    set L := (-y.order).toNat with w842274
    have w270582 : y.order = -(L : ℤ) := by omega
    have hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0 := fun l hl => w631977 y l hl
    have hyL : y.coeff (-(L : ℤ)) ≠ 0 := by
      rw [← w270582, ← HahnSeries.leadingCoeff_eq]
      exact mt HahnSeries.leadingCoeff_eq_zero.mp hy0
    have w328243 : L ∉ C.w658876 := by
      intro hg
      obtain ⟨-, hyc⟩ := w630128 C'.f w370429 y L hL
      rw [hrep, w649911, hC.zero L hg, HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero, mul_zero] at hyc
      exact hyL hyc
    obtain ⟨w800715, htop⟩ := w630128 u w204685 y L hL
    rw [w958020 L w328243] at htop
    have w713276 : (v248192 u y).coeff (-(L : ℤ)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero hyL (zpow_ne_zero _ μ.ne_zero)
    have w132871 := w511546 w713276 w800715
    refine ⟨w132871.trans w270582.symm, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, w132871, htop, HahnSeries.leadingCoeff_eq, w270582, mul_comm]
  obtain ⟨-, w822071, w157481⟩ := cells.w793905 E g C' μ w411446
  obtain ⟨Φ, hΦ, w668656⟩ := w157481 ι' horder
  have w454955 : ∀ a : A, Φ (a.1.map ρ) = ι a := by
    intro a
    have := w668656 ⟨a.1.map ρ, w873359 a.1 (by rw [hCA]; exact a.2)⟩
    rw [← w842365 a]
    exact this.symm
  obtain ⟨C'', w398045, -, hiso⟩ := w822071 Φ hΦ
  refine ⟨Φ, hΦ, w454955, C'', w398045, ?_⟩
  rw [← hiso.2]
  apply le_antisymm
  · show (Algebra.adjoin E (Set.range C'.f)).map (Φ : E⸨X⸩ →ₐ[E] E⸨X⸩) ≤ _
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨b l, (w454955 (b l)).symm⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨a.1.map ρ, w873359 a.1 (by rw [hCA]; exact a.2), w454955 a⟩

end w439130.w705092.w738162.w209100.w357707
