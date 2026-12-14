import P.M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w494574.w911996.w335683
open w439130.w705092.w541206
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem w865688 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : w371391 k y) : w371391 k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem w181852 (k : ℕ) : w371391 k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem w022485 (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem v666190 (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem w674918 {g : ℕ} {C : w569116 R g} (hC : C.v225906) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.w658876 := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.w658876
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.w730648 l hl i hi'

private def w633942 {g : ℕ} (C : w569116 R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem w768794 {g : ℕ} (C : w569116 R g) (j : ℕ) (c : ℕ → R) :
    w633942 C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => w806388 _ _ (hf l))

private theorem w385330 {g : ℕ} {C : w569116 R g} (hC : C.v225906) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : w371391 j (w633942 C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (w633942 C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [w633942, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [w674918 hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [w674918 hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem w222186 {g : ℕ} (C : w569116 R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (w633942 C j c).map ρ = w633942 (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [w633942, w569116.map, HahnSeries.coeff_sum, map_sum]

theorem w115420 (w436464 : w900437) (w158682 : w953830) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : v296206 O g n} (hg : 0 < g) (w740289 : IsUnit (small g : O)) (hD : D.v225906)
    (w373821 : (D.map (residue O)).w839332) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), w575226 1 Ψ ∧
      v524605 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), v804745 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, v080867 (D.val i) L ∈ maximalIdeal O := by
  have hS := w436464.cells.w930249
  obtain ⟨T, hT, w313674⟩ := w373821
  have w732115 : (D.tow569116.map (residue O)).v225906 :=
    ((hS.w814691 O g D.tow569116 hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, w331392⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have w173487 : Φ₁ T = single (-1 : ℤ) 1 := by simpa using w331392
  have w473043 : w575226 1 Φ₁.symm := by
    simpa using (((hS.w700253 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have w971312 : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← w022485, ← w173487, ← map_pow, AlgEquiv.symm_apply_apply]
  have w173729 : ∀ j : ℕ, w371391 j (T ^ j) := fun j => by
    rw [w971312 j]
    exact w865688 w473043 (w181852 j)
  have w711917 : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [w971312 j, AlgEquiv.apply_symm_apply]
  have w951750 : ∀ j, 2 * g ≤ j →
      T ^ j = w633942 (D.tow569116.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have w354342 := ((hS.w814691 _ g _ w732115).1 (T ^ j)).1 (w313674 j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at w354342
    · conv_lhs => rw [w354342]
      rw [Finset.sum_range_succ, (w173729 j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(w173729 j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => w633942 D.tow569116 j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have w220796 : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [w222186]
    simp only [σ, Function.surjInv_eq]
    exact (w951750 j hj).symm
  have w026616 : ∀ j, 2 * g ≤ j → w371391 j (L j) := fun j hj => w385330 hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) w740289
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, w309707⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (w026616 _ le_rfl)
  obtain ⟨w223361, w755122, w300368⟩ :=
    (((hS.w700253 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at w755122
  have w355529 : w223361 = Φ₁ := by
    have w616759 : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) w616759 (w173729 _)
    have h1 : w223361 = Φ₀ := huniq w223361 ⟨w755122, by
      rw [← w220796 _ le_rfl, w300368, w309707, v666190]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [w711917]⟩
    rw [h1, h2]
  have w418967 : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← w300368, w220796 j hj, w355529, w711917]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨w309707, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    w768794 D.tow569116 _ _, rfl⟩, w865688 hΘ (w026616 j hj.1)⟩⟩, fun j hj n => ?_,
    w768794 D.tow569116 _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (w418967 j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← v666190 (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have w573381 := ((w158682 O g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← w573381.2, w220796 _ le_rfl]
    exact (w313674 (2 * g) le_rfl).2 i

end w439130.w705092.w494574.w911996.w335683
