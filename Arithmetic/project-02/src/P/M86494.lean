import P.M73500

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.v476208.w721757

open w439130.w705092.w541206 w439130.w705092.w541206.v476208.w943840

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem w131125 {g : ℕ} (C : w569116 K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, w371391 j y ∧ v804745 (algebraMap O K).range y)
    (Cb : w569116 (ResidueField O) g) (w155199 : Cb.v225906) (w642460 : Cb.v307400) (w050878 : Cb.ring = v579139 C.ring)
    (j N : ℕ) (hj : j ∉ Cb.w658876) (w525050 : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.w658876, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.w658876) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have w160814 := Finset.mem_range.1 hl.1
    refine w358004 C hg hy ?_ N hN ?_
    · rw [← w050878]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := w642460 l (n + l) (by omega)
      simpa [w569116.c] using this
  choose y hyA hyr w328037 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, w155199.w730648 l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have w557112 : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M w557112
  let w289926 : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have w639332 : ∀ n, (∑ l, HahnSeries.C (M⁻¹ w289926 l) * y l).coeff n = ∑ l, M⁻¹ w289926 l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ w289926 l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ w289926 l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ w289926 l)) * (y l).map (algebraMap O K) := by
      change w730568 (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← w752861]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [w639332]
    exact Finset.sum_eq_zero fun l _ => by rw [w328037 l n hn, mul_zero]
  · intro i hi w999028
    have w941877 : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [w639332]
    have := congrFun (congrFun hinv w289926) ⟨i, w941877⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [w289926]
    · have h' : w289926 ≠ ⟨i, w941877⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem w590138 {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (w793207 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have w725415 : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (w793207 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(w793207 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [w725415]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi w307818 => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count w307818⟩
  rw [← w725415]; exact Nat.count_strict_mono w307818 hi

private theorem w636134 {R : Type} [CommRing R] {g : ℕ} (D : w569116 R g) (hD : D.v225906)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.w658876, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.w658876) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases w726199 : l ∈ D.w658876
    · rw [hD.zero l w726199, smul_zero]
    · rw [hyc l w726199, if_neg hl, zero_smul]

private theorem w106145 {g : ℕ} {C : w569116 K g} (hg : 0 < g) (hC : C.v225906)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.w658876 → ∃ a : Fin g, Nat.nth (· ∉ C.w658876) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (w800715 : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.w658876) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases w726199 : l ∈ C.w658876
    · rw [hC.zero l w726199, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl w726199
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [w800715 _ (by omega), zero_smul])

private theorem w183543 {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (w525050 : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (w682459 : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases w160814 : l ≤ N
  · rw [w682459 l hl w160814]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem w300472 (hS : v754175) {g : ℕ} (C : w569116 K g) (hg : 0 < g) (hC : C.v225906)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, w371391 j y ∧ v804745 (algebraMap O K).range y)
    (Cb : w569116 (ResidueField O) g) (w155199 : Cb.v225906) (w642460 : Cb.v307400) (w050878 : Cb.ring = v579139 C.ring) :
    ∃ C' : w569116 K g, C'.v225906 ∧ C'.w658876 = Cb.w658876 ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.w658876 with w677583
  obtain ⟨w317364, w558651, w776430⟩ := w590138 S w155199.card w155199.range
  obtain ⟨w234599, w985009, w472912⟩ := w590138 C.w658876 hC.card hC.range
  have w532205 := (hS.w814691 K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    w131125 C hg hy Cb w155199 w642460 w050878 _ _ (w317364 b).1 (by have := (w317364 b).2; omega) (by omega)
  choose e w703266 heN w682459 using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with w730890
  have w131366 : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    w183543 _ S (by have := (w317364 b).2; omega) (heN b) (w682459 b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.w658876) a)) with hV
  have w736808 : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine w106145 hg hC w532205 w472912 (w703266 b) fun n hn => ?_
    simp only [w730890, HahnSeries.map_coeff, heN b n hn, map_zero]
  have w468119 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [w131366 b _ (w317364 b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [w131366 b' _ (w317364 b).1, if_neg (fun h => hb' (w558651 h).symm), mul_zero]
    · simp
  have w477261 : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le w736808 ?_
    rw [finrank_span_eq_card w468119]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.w658876) a))
  have hunit : IsUnit (C.w635591 (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, w961853, w573381⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply w961853
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.w658876) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [w477261]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have w814361 : β = 0 := by
      funext b
      have h1 := congrFun w573381 b
      simp only [Matrix.vecMul, dotProduct, w569116.w635591, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [w131366 b _ (w317364 b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [w131366 b' _ (w317364 b).1, if_neg (fun h => hb' (w558651 h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, w814361]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.w658876) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.w730648 _ (w234599 a).1 _ (w234599 a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.w730648 _ (w234599 a').1 _ (w234599 a).1, if_neg (fun h => ha' (w985009 h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', w473837, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.w700253 K).1
    ⟨w155199.card, w155199.range⟩).1 hunit
  have w633072 : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have w381221 := (hS.w814691 K g C' hC').1
  have w791421 := (hS.w814691 (ResidueField O) g Cb w155199).1
  refine ⟨C', hC', w473837, w633072, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (w473837 ▸ hj)]; ext; simp
    · rw [w155199.zero j hj]; ext; simp
  · obtain ⟨e, w703266, heN, w682459⟩ := w131125 C hg hy Cb w155199 w642460 w050878 j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine w636134 C' hC' w381221 (w633072 ▸ w703266) j ?_ (w473837 ▸ hj)
      rw [w473837]
      exact w183543 _ S (le_max_left _ _) heN w682459
    · refine w636134 Cb w155199 w791421 (w050878 ▸ ⟨e, w703266, rfl⟩) j ?_ hj
      exact w183543 _ S (le_max_left _ _) heN w682459

end w439130.w705092.w541206.v476208.w721757
