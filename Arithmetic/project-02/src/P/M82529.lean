import P.M30599
import P.M44531
import P.M43320
import P.M73083
import P.M52180

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w494574.w911996
open w541206 w609187 w412776 w335683 w930957

private theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : v296206 R g n) (ρ : R →+* R')
    (p : v185394 n) : (M.map ρ).v493246 p = ρ (M.v493246 p) := by
  rcases p with p | p <;> rfl

private theorem w418588 {g n : ℕ} (hg : 0 < g) {p : v185394 n} (hp : p ∈ w767092 g n) : 1 ≤ p.v668546 := by
  rcases p with p | p
  · rw [w767092, Finset.inl_mem_disjSum, w541206.w767092, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [w767092, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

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


theorem w763849 : w241906 := by
  intro w436464 w158682 w417674 w284780 w549197
  refine ⟨fun R ι _ g n M C' hg w740289 hM w721173 => w498798 w436464 w158682 M C' hg w740289 hM w721173,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg w740289 hM w721173 hint w619423
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, w577480⟩ :=
    w831501 w436464 w158682 w417674 w284780 w549197 hg w740289 hM w721173 a₀ ha₀
  by_contra hno
  have w373821 : (D.map (residue O)).w839332 := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, w895458, hL, w946270, w169742⟩ := w115420 w436464 w158682 hg w740289 hD w373821
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (w436464.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨w865766, hcomm⟩ := w743966 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, w295397, hE, hDE, ⟨z, hz, hzw⟩, w107972⟩ :=
    w499300 w436464 w158682 hD ρ hle hΨ hy w895458 hL w946270 w169742
  have w395151 : IsUnit (small g : O') := by simpa using w740289.map ρ
  have w675665 : (D.map (algebraMap O K)).v225906 := ((w284780 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have w315479 := (w284780 K g n M hg hM).2.2.2.2.2.2 _ w865766
  obtain ⟨Φ', w763155⟩ := w315479.2.2 _ μ Φ w675665 w577480
  have w428092 : (D.map (algebraMap O K)).map w865766 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : w865766.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [w428092] at w763155
  have w297402 : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).v225906 :=
    ((w284780 O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((w284780 _ g n (M.map w865766) hg w315479.1).2.2.2.1 _ _ _ w297402 w763155).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, w006117⟩ := w585389 w436464 w158682 w417674 w284780 w549197 hg
    w395151 w315479.1 (w700411 w284780 w865766 hg hM w721173) hE hCE hz hzw w107972
  obtain ⟨p, hp, hpn⟩ := w619423 a'
  apply hpn
  apply w956769 ρ w865766 hcomm
  have hw := w418588 hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.v668546 = m := ⟨p.v668546.toNat, by omega⟩
  have h3 := w006117.2 p
  rw [w919503, w919503, hm] at h3
  refine ⟨π ^ m * D₃.v493246 p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((w865766 μ) ^ m * (ν : FractionRing O') ^ m * w865766 ((M' a').v493246 p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((w865766 μ) ^ m * w865766 ((M' a').v493246 p)) := by ring
    _ = (w865766 μ) ^ m * w865766 ((M' a').v493246 p) := by rw [w295397, one_pow, one_mul]

end w439130.w705092.w494574.w911996
