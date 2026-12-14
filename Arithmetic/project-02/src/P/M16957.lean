import P.M83913

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.v476208
open HahnSeries (single)

private theorem w978992 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : w569116 R g)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := by
  rfl

private theorem w001678 (hL : w857110) {R : Type} [CommRing R] {g : ℕ} {C C' C'' : w569116 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h₁ : C.v463352 C' μ Φ) (h₂ : C'.v463352 C'' ν Ψ) : C.v463352 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hL R).2 μ).2 Φ h₁.1).2.1 ν Ψ h₂.1, ?_⟩
  rw [← h₂.2, ← h₁.2, Subalgebra.map_map]
  rfl

private theorem v187437 (hS : v754175) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C C' : w569116 R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (ρ : R →+* R') (hC : C.v225906) (hC' : C'.v225906) (h : C.v463352 C' μ Φ) :
    ∃ Φ', (C.map ρ).v463352 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', w763155, hcomm⟩ := (((hS.w700253 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hS.w814691 R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h w763155 hcomm⟩

private theorem w700411 (hS : v754175) (w862524 : w753846) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g : ℕ} (hg : 0 < g) (w740289 : IsUnit (small g : K)) {C : w569116 K g} {C' : ι → w569116 K g} (hC : C.v225906)
    (h : C.w220208 C') : (C.map ρ).w220208 (fun a => (C' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, w050337⟩ := h.1 a
    have w573381 : (C' a).v225906 := w050337.1.2.1
    have hm := (hS.w814691 K g (C' a) w573381).2.2.2.2.2.1 K' ρ
    refine ⟨ρ ∘ b, ((w862524 K g C hg w740289 hC).1 _ _ _ w050337.1).2.2 K' ρ, hm.2.2.1 w050337.2.1, ?_⟩
    rw [hm.2.1]
    exact w050337.2.2.map ρ
  · rw [w978992] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, w978992]⟩

private theorem w235953 (hS : v754175) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (w740289 : IsUnit (small g : O)) {E : w569116 K g} (hE : E.v225906)
    {z : ℕ → K⸨X⸩} (hz : v524605 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w799828 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), v804745 ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have w947071 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using w740289.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg w947071 hE).1 z hz hzw
  by_cases w328243 : h ∈ E.w658876
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h w328243, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have w055743 : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), w055743, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (w806388 _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.w658876 := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.w730648 h w328243 m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl

private theorem w585389 (hS : v754175) (w849866 : v827334) (w113497 : w557413) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (w740289 : IsUnit (small g : O)) {C : w569116 K g} {C' : ι → w569116 K g} (hC : C.v225906) (w721173 : C.w220208 C')
    {E : w569116 K g} (hE : E.v225906) {ν : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : C.v463352 E ν Φ) {z : ℕ → K⸨X⸩}
    (hz : v524605 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w799828 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j)) :
    ∃ (a : ι) (D : w569116 O g), D.v225906 ∧ (C' a).w644832 ν (D.map (algebraMap O K)) ∧ (D.map (residue O)).v307400 := by
  have w947071 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using w740289.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg w947071 hE).1 z hz hzw
  obtain ⟨D₀, w341762, w633072, -⟩ := w849866 O K g E hg hE
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => w235953 hS hg w740289 hE hz hzw h hh)
  obtain ⟨a, D', -, hD', hs, -, hex⟩ :=
    w113497 O K ι g C C' D₀ ν Φ hg w740289 hC w721173 w341762 ⟨hΦ.1, hΦ.2.trans w633072.symm⟩
  exact ⟨a, D', hD', hs, hex⟩

private theorem w012844 {R : Type} [CommRing R] {g : ℕ} {C C' C'' : w569116 R g} {μ : Rˣ}
    (h' : C.w644832 μ C') (h'' : C.w644832 μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [w569116.c, add_sub_cancel_right] at a b
  rw [a, b]

private theorem w910284 (hS : v754175) {R : Type} [CommRing R] {g : ℕ} {C C' : w569116 R g} {μ : Rˣ}
    (hC : C.v225906) (h : C.w644832 μ C') : ∃ Φ, C.v463352 C' μ Φ := by
  obtain ⟨C'', Φ, -, hs, hi, -⟩ := (hS.w814691 R g C hC).2.2.2.2.1 μ
  exact ⟨Φ, w012844 hs h ▸ hi⟩

private theorem w831501 (hS : v754175) (w849866 : v827334) (w113497 : w557413) {O K ι : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {g : ℕ} (hg : 0 < g)
    (w740289 : IsUnit (small g : O)) {C : w569116 K g} {C' : ι → w569116 K g} {μ : Kˣ} (hC : C.v225906)
    (w721173 : C.w220208 C') (a₀ : ι) (ha₀ : ∀ p ∈ w767092 g, (μ : K) ^ p.2 * (C' a₀).c p.1 p.2 ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : w569116 O g) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.v225906 ∧ (C' a).w644832 μ (D.map (algebraMap O K)) ∧
      C.v463352 (D.map (algebraMap O K)) μ Φ := by
  obtain ⟨b, ⟨-, w573381, -, Φ₁, hΦ₁, -⟩, hN, -⟩ := w721173.1 a₀
  obtain ⟨E, Φ₂, w960514, w845739, w952469, -, -, w530810, -⟩ := (hS.w814691 K g (C' a₀) w573381).2.2.2.2.1 μ
  have w374189 := hS.w814691 K g E w960514
  have hchain : v524605 g E.ring E.f := by
    refine ⟨(w530810 hN).1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, w374189.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      w799828 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (w374189.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have h1 : E.c j (w : ℤ) = _ := w845739.2 j w
      have hmem : ((j, (w : ℤ)) : ℕ × ℤ) ∈ w767092 g := by
        simp only [w767092, Finset.mem_product, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by omega, by exact_mod_cast hw⟩
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  obtain ⟨a, D, hD, hDs, -⟩ := w585389 hS w849866 w113497 hg w740289 hC w721173 w960514
    (by simpa using w001678 hS.w700253 hΦ₁ w952469) hchain hzw
  obtain ⟨b', ⟨-, hv', -, Φ₃, hΦ₃, -⟩, -, -⟩ := w721173.1 a
  obtain ⟨w805495, w525122⟩ := w910284 hS hv' hDs
  exact ⟨a, D, _, hD, hDs, by simpa using w001678 hS.w700253 hΦ₃ w525122⟩

private theorem w743966 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ w865766 : K →+* FractionRing O', ∀ o, w865766 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem w956769 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (w865766 : K →+* K') (hcomm : ∀ o, w865766 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : w865766 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu

private theorem w499300 (hS : v754175) (w530436 : w032881) {O O' : Type} [CommRing O] [IsLocalRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g : ℕ} {D : w569116 O g} (hD : D.v225906)
    (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} (hΨ : w575226 1 Ψ)
    (hy : v524605 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (w895458 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : w569116 (FractionRing O') g) (Θ : _ ≃ₐ[FractionRing O'] _),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.v225906 ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).v463352 E ν Θ ∧ ∃ z, v524605 g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          w799828 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j) := by
  classical
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, w712934⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have w422071 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 w712934
  have w452736 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact w712934.ne_zero
  set ν : K'ˣ := (Units.mk0 _ w452736)⁻¹ with hν
  have w295397 : algebraMap O' K' π * ν = 1 := by simp [hν, w452736]
  have hL := hS.w700253
  obtain ⟨w306442, w795795, w701458⟩ := (((hL O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at w795795
  obtain ⟨Θ, hΘ, w731313⟩ := ((hL K').2 ν).1
  have hT : w575226 ν (w306442.trans Θ) := by
    simpa using (((hL K').2 1).2 w306442 w795795).2.1 ν Θ hΘ
  have hX := (hS.w814691 O g D hD).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (w530436 K' g (D.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, w731313, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  refine ⟨π, ν, E, w306442.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 w712934.not_isUnit, w295397, hE, hXE,
    fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine w806388 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [w701458]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := w895458 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← w422071]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have w462571 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [w462571, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [w295397, one_pow, mul_one]
        _ = _ := by ring

private theorem w753714 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : w569116 R g) (ρ : R →+* R') (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := by
  rfl

theorem w873289 : w033186 := by
  intro hS w862524 w530436 w251088 w849866 w113497 w604275 O K ι _ _ _ _ _ _ g C C' μ hg w740289 hC w721173 hint w619423
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, w577480⟩ := w831501 hS w849866 w113497 hg w740289 hC w721173 a₀ ha₀
  by_contra hno
  have w373821 : (D.map (residue O)).w839332 := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, hΨ, hy, w895458⟩ := w604275 O g D hg w740289 hD w373821
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (w251088 O).2 ((4 * g + 2) ^ 2)
  obtain ⟨w865766, hcomm⟩ := w743966 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, w295397, hE, hDE, z, hz, hzw⟩ := w499300 hS w530436 hD ρ hle hΨ hy w895458
  have w395151 : IsUnit (small g : O') := by simpa using w740289.map ρ
  have w588545 : IsUnit (small g : K) := by simpa using w740289.map (algebraMap O K)
  have w675665 : (D.map (algebraMap O K)).v225906 := ((hS.w814691 O g D hD).2.2.2.2.2.1 K (algebraMap O K)).1
  have w553929 : (C.map w865766).v225906 := ((hS.w814691 K g C hC).2.2.2.2.2.1 _ w865766).1
  obtain ⟨Φ', w763155⟩ := v187437 hS w865766 hC w675665 w577480
  have w428092 : (D.map (algebraMap O K)).map w865766 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    rw [w978992]
    congr 1
    exact RingHom.ext hcomm
  rw [w428092] at w763155
  have hCE := w001678 hS.w700253 w763155 hDE
  obtain ⟨a', D₃, -, w006117, -⟩ := w585389 hS w849866 w113497 hg w395151 w553929
    (w700411 hS w862524 w865766 hg w588545 hC w721173) hE hCE hz hzw
  obtain ⟨p, hp, hpn⟩ := w619423 a'
  apply hpn
  apply w956769 ρ w865766 hcomm
  have hw : 1 ≤ p.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p.2 = n := ⟨p.2.toNat, by omega⟩
  have h3 := w006117.2 p.1 p.2
  rw [w753714, w753714, hn] at h3
  refine ⟨π ^ n * D₃.c p.1 p.2, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hn, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ n * ((w865766 μ) ^ n * (ν : FractionRing O') ^ n * w865766 ((C' a').c p.1 n))
      = (algebraMap O' (FractionRing O') π * ν) ^ n * ((w865766 μ) ^ n * w865766 ((C' a').c p.1 n)) := by ring
    _ = (w865766 μ) ^ n * w865766 ((C' a').c p.1 n) := by rw [w295397, one_pow, one_mul]

end w439130.w705092.w541206.v476208
