import P.M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w494574.w911996.w930957
open w541206
open HahnSeries (single)

theorem w797675 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    v080867 p (single (-(k : ℤ)) c) = c * p k := by
  unfold v080867
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem w499300 (w436464 : w900437) (w158682 : w953830) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : v296206 O g n}
    (hD : D.v225906) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : w575226 1 Ψ)
    (hy : v524605 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (w895458 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (w946270 : Ψ L = y (2 * g)) (w169742 : ∀ i, v080867 (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : v296206 (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.v225906 ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).v463352 E ν Θ ∧ (∃ z, v524605 g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          w799828 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := w436464.cells.w930249
  have w530436 := w436464.cells.w793905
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
  have hL' := hS.w700253
  obtain ⟨w306442, w795795, w701458⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at w795795
  obtain ⟨Θ, hΘ, w731313⟩ := ((hL' K').2 ν).1
  have hT : w575226 ν (w306442.trans Θ) := by
    simpa using (((hL' K').2 1).2 w306442 w795795).2.1 ν Θ hΘ
  have hX := (hS.w814691 O g D.tow569116 hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (w530436 K' g (D.tow569116.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, w731313, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have w167635 : ∀ i, w884527 (D.tow569116.map σ) (σ ∘ D.val i) ∧
      ∀ x, v080867 (σ ∘ D.val i) (x.map σ) = σ (v080867 (D.val i) x) :=
    fun i => (w158682 O g D.tow569116 hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((w158682 K' g (D.tow569116.map σ) hX.1).2 _ (w167635 i).1).2.2.2.2.2 E ν (w306442.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have w017274 : ∀ i, v080867 (q i) ((w306442.trans Θ) (L.map σ)) = σ (v080867 (D.val i) L) := by
    intro i
    rw [← (w167635 i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have w309707 : (w306442.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, w701458, w946270, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [w731313, hm, Units.val_zpow_eq_zpow_val]
    by_cases w575453 : m = -((2 * g : ℕ) : ℤ)
    · subst w575453
      simp
    · rw [HahnSeries.coeff_single_of_ne w575453, HahnSeries.coeff_single_of_ne w575453, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, w306442.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 w712934.not_isUnit, w295397,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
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
  ·
    have w573381 := w017274 i
    rw [w309707, w797675] at w573381
    have h2 : ρ (v080867 (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← w422071]
      exact hle (Ideal.mem_map_of_mem ρ (w169742 i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have w998494 : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (v080867 (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (v080867 (D.val i) L) = algebraMap O' K' (ρ (v080867 (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at w573381
    have w541749 : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left w295397]
    rw [w541749] at w573381
    have w462571 : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [w462571] at w573381
    have w713276 : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ w452736
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ w713276
    rw [mul_comm (q i (2 * g)), w573381]
    ring

end w439130.w705092.w494574.w911996.w930957
