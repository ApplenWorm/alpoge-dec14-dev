import P.M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing HahnSeries

namespace w439130.w705092.w541206.v476208

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem w974962 (C : w569116 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem w978992 (C : w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := rfl

private theorem w948036 {C₁ C₂ : w569116 R g} (hg : C₁.w658876 = C₂.w658876) (hc : ∀ j w, C₁.c j w = C₂.c j w) :
    C₁ = C₂ := by
  obtain ⟨S₁, f₁⟩ := C₁
  obtain ⟨S₂, f₂⟩ := C₂
  obtain rfl : S₁ = S₂ := hg
  congr
  funext j
  ext n
  have h := hc j (n + j)
  simpa [w569116.c] using h

private theorem w260935 (ρ : R →+* R') : (single (1 : ℤ) (1 : R)).map ρ = single 1 1 := by
  ext n
  simp only [map_coeff, coeff_single]
  split_ifs <;> simp

private theorem w120104 (s : Finset ℕ) (a : ℕ → R) (f : ℕ → R⸨X⸩) (n : ℤ) :
    (∑ l ∈ s, a l • f l).coeff n = ∑ l ∈ s, a l * (f l).coeff n := by
  rw [coeff_sum]
  simp [coeff_smul]

private theorem w609569 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun l hl => coeff_eq_zero_of_lt_order (by omega)⟩

private theorem w387456 (hS : v754175) {C : w569116 R g} (hC : C.v225906) {y : R⸨X⸩} (hy : y ∈ C.ring)
    {N : ℕ} (hN : ∀ l : ℕ, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [((hS.w814691 R g C hC).1 y).1 hy]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff (-(l : ℤ)) • C.f l = 0; rw [hN l (not_lt.1 h), zero_smul])

private theorem w897566 (hS : v754175) {C : w569116 R g} (hC : C.v225906) {φ : R →+* R'}
    (hφ : Function.Injective φ) {z : R⸨X⸩} (hz : z.map φ ∈ (C.map φ).ring) : z ∈ C.ring := by
  obtain ⟨N, hN⟩ := w609569 z
  have w903810 := ((hS.w814691 R g C hC).2.2.2.2.2.1 R' φ).1
  have w900040 := w387456 hS w903810 hz (N := N) fun l hl => by simp [hN l hl]
  have hw : ∑ l ∈ Finset.range N, z.coeff (-(l : ℤ)) • C.f l ∈ C.ring :=
    Subalgebra.sum_mem _ fun l _ => w806388 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  convert hw
  ext n
  apply hφ
  have h := congrArg (fun y : R'⸨X⸩ => y.coeff n) w900040
  simp only [map_coeff, w120104] at h ⊢
  rw [h, map_sum]
  simp [w569116.map]

private theorem w213086 (hS : v754175) {C₁ C₂ : w569116 R g} (h₂ : C₂.v225906) (h : C₁.ring ≤ C₂.ring)
    (ρ : R →+* R') : (C₁.map ρ).ring ≤ (C₂.map ρ).ring :=
  Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    exact ((hS.w814691 R g C₂ h₂).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (h (Algebra.subset_adjoin ⟨j, rfl⟩)))

private theorem w001678 (hS : v754175) {C₁ C₂ C₂' C₃ : w569116 R g} {μ ν κ : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.v463352 C₂ μ Φ) (h₂ : C₂'.v463352 C₃ ν Ψ) (hr : C₂.ring = C₂'.ring) (hκ : μ * ν = κ) :
    C₁.v463352 C₃ κ (Φ.trans Ψ) := by
  refine ⟨hκ ▸ (((hS.w700253 R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  have hc : ((Φ.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩).comp Φ := rfl
  rw [hc, ← Subalgebra.map_map, h₁.2, hr, h₂.2]

private theorem w485366 (hS : v754175) {C₁ C₂ : w569116 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C₁.v463352 C₂ μ Φ) : C₂.v463352 C₁ μ⁻¹ Φ.symm := by
  refine ⟨(((hS.w700253 R).2 μ).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  convert Subalgebra.map_id C₁.ring
  ext y
  simp

private theorem v187437 (hS : v754175) {C₁ C₂ : w569116 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h₁ : C₁.v225906) (h₂ : C₂.v225906) (h : C₁.v463352 C₂ μ Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (C₁.map ρ).v463352 (C₂.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', w763155, hy⟩ := (((hS.w700253 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.w814691 R g C₁ h₁).2.2.2.2.2.1 R' ρ).2.2.2.2 C₂ μ Φ Φ' h₂ h w763155 hy, hy⟩

private theorem w622418 (hS : v754175) {C : w569116 R g} (hC : C.v225906) (he : C.v307400) {y : R⸨X⸩}
    (hy : y ∈ C.ring) {i : ℕ} (hi : i ∈ C.w658876) (w800715 : ∀ n < -(i : ℤ), y.coeff n = 0) :
    y.coeff (-(i : ℤ)) = 0 := by
  have hN : ∀ l : ℕ, i + 1 ≤ l → y.coeff (-(l : ℤ)) = 0 := fun l hl => w800715 _ (by omega)
  rw [w387456 hS hC hy hN, w120104]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  · have h0 := he l ((l : ℤ) - i) (by omega)
    rw [w569116.c, show (l : ℤ) - i - l = -(i : ℤ) by ring] at h0
    rw [h0, mul_zero]
  · rw [hC.zero _ hi, HahnSeries.coeff_zero, mul_zero]

private theorem w122480 {k : Type} [Field k] (hS : v754175) {C₁ C₂ : w569116 k g} {μ : kˣ}
    {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h₁ : C₁.v225906) (h₂ : C₂.v225906) (he : C₁.v307400) (w473837 : C₂.w658876 = C₁.w658876)
    (h : C₁.v463352 C₂ μ Φ) : C₂.v307400 := by
  intro j w hw
  by_contra w713276
  have hy0 : C₂.f j ≠ 0 := fun h0 => w713276 (by rw [w569116.c, h0, HahnSeries.coeff_zero])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (C₂.f j).order = -(i : ℤ) := by
    have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero w713276
    exact ⟨(-(C₂.f j).order).toNat, by omega⟩
  have hm : (C₂.f j).order ≤ w - j := order_le_of_coeff_ne_zero w713276
  have hlead : (C₂.f j).coeff (-(i : ℤ)) ≠ 0 := hi ▸ (mt coeff_order_eq_zero.1 hy0)
  by_cases hig : i ∈ C₂.w658876
  · have hyr : C₂.f j ∈ C₂.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hyr
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hyr
    change Φ z = C₂.f j at hzy
    have w333658 : z ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [← hzy, map_zero])
    have hc := h.1 z.order z fun n hn => coeff_eq_zero_of_lt_order hn
    rw [hzy] at hc
    have hne' : (C₂.f j).coeff z.order ≠ 0 := by
      rw [hc.2]
      exact mul_ne_zero (Units.ne_zero _) ((mt coeff_order_eq_zero.1 w333658))
    have hle : (C₂.f j).order ≤ z.order := order_le_of_coeff_ne_zero hne'
    have w112245 : z.order ≤ (C₂.f j).order := by
      by_contra hlt
      exact (mt coeff_order_eq_zero.1 hy0) (hc.1 _ (not_le.1 hlt))
    have hzi : z.order = -(i : ℤ) := by omega
    refine (mt coeff_order_eq_zero.1 w333658) ?_
    rw [hzi]
    exact w622418 hS h₁ he hz (w473837 ▸ hig) fun n hn => coeff_eq_zero_of_lt_order (hzi ▸ hn)
  · have hj : j ∉ C₂.w658876 := fun w940972 => hy0 (h₂.zero j w940972)
    have h0 := h₂.w730648 j hj i hig
    simp only [show i ≠ j by omega, ↓reduceIte] at h0
    exact hlead h0

private theorem w303945 {φ : R →+* R'} (hφ : Function.Injective φ) (y : R'⸨X⸩)
    (h : ∀ n, y.coeff n ∈ φ.range) : ∃ u : R⸨X⸩, u.map φ = y := by
  choose c hc using h
  refine ⟨⟨c, y.isPWO_support.mono fun n hn h0 => hn ?_⟩, ?_⟩
  · apply hφ
    rw [hc, h0, map_zero]
  · ext n
    exact hc n

private theorem w987575 {O K O' L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsLocalRing O'] [Field L]
    (ρ : O →+* O') (hρ : (maximalIdeal O).map ρ ≤ maximalIdeal O') (σ : O' →+* L) (hσ : Function.Injective σ)
    (τ : K →+* L) (hτ : ∀ x, τ (algebraMap O K x) = σ (ρ x)) {x : K} {y : O'} (hxy : τ x = σ y) :
    x ∈ (algebraMap O K).range := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  by_cases hu : IsUnit t
  · refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : x⁻¹ * algebraMap O K ↑hu.unit⁻¹ = 1 := by
      rw [← ht, ← map_mul, IsUnit.mul_val_inv, map_one]
    apply mul_left_cancel₀ (inv_ne_zero hx)
    rw [h1, inv_mul_cancel₀ hx]
  · exfalso
    have w610867 : ρ t ∈ maximalIdeal O' := hρ (Ideal.mem_map_of_mem ρ ((mem_maximalIdeal t).2 hu))
    have h1 : σ (ρ t * y) = σ 1 := by
      rw [map_mul, ← hτ, ht, ← hxy, ← map_mul, inv_mul_cancel₀ hx, map_one, map_one]
    exact (mem_maximalIdeal _).1 w610867 (IsUnit.of_mul_eq_one _ (hσ h1))

theorem w081678 : w188991 := by
  intro hS w862524 w530436 hH hE hM O K ι _ _ _ _ _ _ g C C' D μ Φ hg w740289 w553929 w721173 w675665 hiso
  classical
  have w482950 := hS.w814691
  have w686387 := hS.w700253
  set φ := algebraMap O K with w121837
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  have w730030 := (w482950 O g D w675665).2.2.2.2.2.1 K φ
  have w604104 := w730030.1
  obtain ⟨D₀, w783835, w519538, w363570⟩ := hM O K g (D.map φ) hg w604104
    (fun j hj => ⟨(D.map φ).f j, Algebra.subset_adjoin ⟨j, rfl⟩,
      (w482950 K g _ w604104).2.1 j hj.1, fun n => ⟨(D.f j).coeff n, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => ⟨(D.f h).coeff n, by rw [one_smul]; rfl⟩⟩)
  have w337863 := ((w482950 O g D₀ w783835).2.2.2.2.2.1 K φ).1
  obtain ⟨O', _, _, _, _, ρ, w550054, w586188, -⟩ := (hE O).1
  have w314729 : ∀ x, x ∈ maximalIdeal O → ρ x ∈ maximalIdeal O' := fun x hx =>
    w586188 ▸ Ideal.mem_map_of_mem ρ hx
  have w700272 : ∀ x, ρ x ∈ maximalIdeal O' → x ∈ maximalIdeal O := fun x hx =>
    (mem_maximalIdeal x).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map ρ)
  have w162527 := (w482950 O g D₀ w783835).2.2.2.2.2.1 O' ρ
  have w395151 : IsUnit (small g : O') := by simpa using w740289.map ρ
  have w864326 : ((D₀.map ρ).map (residue O')).v307400 := by
    intro j w hw
    have h0 := w363570 j w hw
    rw [w974962, residue_eq_zero_iff] at h0 ⊢
    exact w314729 _ h0
  obtain ⟨b, E, ⟨⟨-, w960514, w109029, Φ₁, hΦ₁, -⟩, w530810, w074646⟩⟩ := hH O' g (D₀.map ρ) hg w395151 w162527.1 w864326
  let L := FractionRing O'
  let σ := algebraMap O' L
  have hσ : Function.Injective σ := IsFractionRing.injective O' L
  have w322423 : Function.Injective (σ.comp ρ) := hσ.comp w550054
  let τ : K →+* L := IsFractionRing.lift w322423
  have hτ : ∀ x, τ (φ x) = σ (ρ x) := IsFractionRing.lift_algebraMap w322423
  have w041316 : τ.comp φ = σ.comp ρ := RingHom.ext hτ
  have w149333 : IsUnit (small g : L) := by simpa using w395151.map σ
  have w863140 := (w482950 K g C w553929).2.2.2.2.2.1 L τ
  obtain ⟨Φ₂, hΦ₂, -⟩ := v187437 hS w553929 w604104 hiso τ
  have hr₁ : ((D.map φ).map τ).ring = ((D₀.map ρ).map σ).ring := by
    rw [w978992 D₀ ρ σ, ← w041316, ← w978992]
    exact le_antisymm (w213086 hS w337863 w519538.ge τ) (w213086 hS w604104 w519538.le τ)
  obtain ⟨Φ₃, hΦ₃, w449709⟩ := v187437 hS w162527.1 w960514 hΦ₁ σ
  have w974015 := (w482950 O' g E w960514).2.2.2.2.2.1 L σ
  obtain ⟨G, w938284, w405861, w391614, w517743, -, w462811, w495959, -⟩ :=
    (w482950 L g (E.map σ) w974015.1).2.2.2.2.1 (Units.map (τ : K →* L) μ)⁻¹
  have w868705 : (C.map τ).v463352 G 1 ((Φ₂.trans Φ₃).trans w938284) :=
    w001678 hS (w001678 hS hΦ₂ hΦ₃ hr₁ (κ := Units.map (τ : K →* L) μ) (by simp)) w517743 rfl (by simp)
  have w225683 : G.v645707 := w495959 (w974015.2.2.1 w530810)
  obtain ⟨b', hb', -⟩ := (w862524 L g (C.map τ) hg w149333 w863140.1).2 G _ w405861 w868705 w225683.1
  have w112934 : IsUnit G.v511422 := by rw [w462811, w974015.2.1]; exact w074646.map σ
  obtain ⟨a, ha⟩ := w721173.2 L τ G.w658876 b' G ⟨hb', w225683, w112934⟩
  obtain ⟨b₀, ⟨⟨-, w411446, -, w805495, w525122, -⟩, -, -⟩⟩ := w721173.1 a
  obtain ⟨H, w172159, w878389, hHs, w069241, -⟩ := (w482950 K g (C' a) w411446).2.2.2.2.1 μ
  have w076112 : ∀ j w, τ (H.c j w) = σ (E.c j w) := by
    intro j w
    have hμ : τ ((μ ^ w : Kˣ) : K) = ((Units.map (τ : K →* L) μ ^ w : Lˣ) : L) := by
      rw [← map_zpow]; rfl
    rw [hHs.2 j w, map_mul, ← w974962, ← ha, w391614.2 j w, w974962, hμ, ← mul_assoc, ← Units.val_mul,
      ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
  obtain ⟨D', w630283, w237083, -⟩ := (w482950 K g H w878389).2.2.2.2.2.2 O φ hφ fun j w =>
    w987575 ρ w586188.le σ hσ τ hτ (w076112 j w)
  have w714950 : ∀ j w, ρ (D'.c j w) = E.c j w := by
    intro j w
    apply hσ
    rw [← hτ, ← w974962 D' φ, w237083, w076112]
  have w389957 : D'.map ρ = E := by
    refine w948036 ?_ fun j w => w714950 j w
    change (D'.map φ).w658876 = (E.map σ).w658876
    rw [w237083, hHs.1]
    change ((C' a).map τ).w658876 = _
    rw [← ha, w391614.1]
  obtain ⟨w968386, w004894, -⟩ := v187437 hS w162527.1 w960514 hΦ₁ (residue O')
  have w348608 : (E.map (residue O')).v307400 :=
    w122480 hS ((w482950 O' g _ w162527.1).2.2.2.2.2.1 _ (residue O')).1
      ((w482950 O' g E w960514).2.2.2.2.2.1 _ (residue O')).1 w864326 w109029 w004894
  have w885928 : (D'.map (residue O)).v307400 := by
    intro j w hw
    have h0 := w348608 j w hw
    rw [w974962, residue_eq_zero_iff, ← w714950] at h0
    rw [w974962, residue_eq_zero_iff]
    exact w700272 _ h0
  have w477184 := (w482950 O g D' w630283).2.2.2.2.2.1 K φ
  set w066164 := (Φ.symm.trans w805495).trans w172159 with w396429
  have w774032 : (D.map φ).v463352 (D'.map φ) 1 w066164 := by
    rw [w237083]
    exact w001678 hS (w001678 hS (w485366 hS hiso) w525122 rfl (κ := μ⁻¹) (by simp)) w069241 rfl (by simp)
  obtain ⟨w427672, w309707, w949523⟩ := v187437 hS w604104 w477184.1 w774032 τ
  have w840537 : (D'.map φ).map τ = E.map σ := by
    rw [w978992, w041316, ← w978992, w389957]
  have w726786 : ((D.map φ).map τ).v463352 ((D'.map φ).map τ) 1 w427672 := by simpa using w309707
  have w273349 : ((D.map φ).map τ).v463352 ((D'.map φ).map τ) 1 Φ₃ := by
    rw [w840537]
    exact ⟨by simpa using hΦ₃.1, by rw [hr₁]; exact hΦ₃.2⟩
  have w033579 : ((D.map φ).map τ).v225906 := ((w482950 K g _ w604104).2.2.2.2.2.1 L τ).1
  have w670892 : w427672 = Φ₃ := (w530436 L g _ 1 w033579).1 _ w427672 Φ₃ hg w149333.ne_zero w726786 w273349
  have hu : ∀ n, (w066164 (single 1 1)).coeff n ∈ φ.range := by
    intro n
    refine w987575 ρ w586188.le σ hσ τ hτ (y := (Φ₁ (single 1 1)).coeff n) ?_
    have h1 := congrArg (fun y => y.coeff n) (w949523 (single 1 1))
    have h2 := congrArg (fun y => y.coeff n) (w449709 (single 1 1))
    simp only [w260935, map_coeff] at h1 h2
    rw [← h1, ← h2, w670892]
  obtain ⟨u, hu'⟩ := w303945 hφ _ hu
  have w876940 := w774032.1 1 (single 1 1) fun m hm => coeff_single_of_ne hm.ne
  have hcoeff : ∀ n, φ (u.coeff n) = (w066164 (single 1 1)).coeff n := fun n => by
    rw [← hu']; rfl
  have hu1 : u.coeff 1 = ((1 : Oˣ) : O) := hφ (by rw [hcoeff, w876940.2]; simp)
  have hu0 : ∀ n < 1, u.coeff n = 0 := fun n hn => hφ (by rw [hcoeff, w876940.1 n hn, map_zero])
  obtain ⟨Ψ, ⟨hΨ, w198739⟩, -⟩ := hS.w168787 O 1 u hu1 hu0
  obtain ⟨w193289, w894281, w544371⟩ := (((w686387 O).2 1).2 Ψ hΨ).2.2.1 K φ
  have w747756 : w193289 = w066164 := by
    have hex := hS.w168787 K 1 (w066164 (single 1 1)) (by rw [w876940.2]; simp) w876940.1
    refine hex.unique ⟨by simpa using w894281, ?_⟩ ⟨w774032.1, rfl⟩
    rw [← w260935 φ, w544371, w198739, hu', w260935]
  have w121086 : ∀ y, (Ψ y).map φ = w066164 (y.map φ) := fun y => by rw [← w544371, w747756]
  refine ⟨a, D', Ψ, w630283, w237083 ▸ hHs, ⟨hΨ, le_antisymm ?_ ?_⟩, w885928⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply w897566 hS w630283 hφ
    change (Ψ z).map φ ∈ _
    rw [w121086, ← w774032.2]
    exact Subalgebra.mem_map.2 ⟨_, w730030.2.2.2.1 z hz, rfl⟩
  · intro y hy
    have hmem : Ψ.symm y ∈ D.ring := by
      apply w897566 hS w675665 hφ
      have hy' : y.map φ ∈ (D'.map φ).ring := w477184.2.2.2.1 y hy
      rw [← w774032.2] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy'
      have hz' : (Ψ.symm y).map φ = z := by
        apply w066164.injective
        rw [← w121086, AlgEquiv.apply_symm_apply]
        exact hzy.symm
      rw [hz']
      exact hz
    exact Subalgebra.mem_map.2 ⟨_, hmem, Ψ.apply_symm_apply y⟩

end w439130.w705092.w541206.v476208
