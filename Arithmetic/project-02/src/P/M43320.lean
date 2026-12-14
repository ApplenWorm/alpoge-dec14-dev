import P.M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w494574.w911996.w412776
open w541206
open HahnSeries (single)

private theorem w235953 (hS : v476208.v754175) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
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


private theorem w797675 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    v080867 p (single (-(k : ℤ)) 1) = p k := by
  unfold v080867
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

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


theorem w585389 (w436464 : w900437) (w158682 : w953830) (w417674 : w980936)
    (w284780 : w112589) (w549197 : w421479)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (w740289 : IsUnit (small g : O)) {M : v296206 K g n}
    {M' : ι → v296206 K g n} (hM : M.v225906) (w721173 : M.w220208 M') {E : v296206 K g n} (hE : E.v225906) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.v463352 E ν Φ) {z : ℕ → K⸨X⸩} (hz : v524605 g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w799828 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (w107972 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : v296206 O g n), D.v225906 ∧ (M' a).w644832 ν (D.map (algebraMap O K)) := by
  classical
  have hS := w436464.cells.w930249
  have w947071 : IsUnit (small g : (algebraMap O K).range) := by
    simpa using w740289.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.tow569116 hg w947071 hE.1).1 z hz hzw
  obtain ⟨D₀, w341762, w633072, -⟩ := w436464.cells.model O K g E.tow569116 hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => w235953 hS hg w740289 hE.1 hz hzw h hh)
  have w959341 : (D₀.map (algebraMap O K)).v225906 :=
    ((hS.w814691 O g D₀ w341762).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.tow569116.v463352 (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.w700253 K).1, ?_⟩
    rw [w633072]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have w167635 : ∀ i, ∃ p₀ : ℕ → O, w884527 D₀ p₀ ∧
      ∀ j, E.val i j = v080867 (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (w158682 K g E.tow569116 hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', w022950⟩, -⟩, w483853⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl w959341 hiso
    have w797337 : p' (2 * g) = E.val i (2 * g) := by
      have h := w483853 p' hp' w022950 (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = v080867 p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [w797675, w797675] at h
      exact h.symm
    have hmonic : w371391 (2 * g) (D₀.f (2 * g)) := (hS.w814691 O g D₀ w341762).2.1 (2 * g) le_rfl
    have w012739 : v080867 p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((w158682 K g _ w959341).2 p' hp').2.1 (2 * g)
      change v080867 p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, w797337]
      exact w107972 i
    obtain ⟨p₀, hp₀, w041119⟩ := w417674 O K g (2 * g) D₀ p' (D₀.f (2 * g)) w341762 hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic w012739
    exact ⟨p₀, hp₀, fun j => by rw [w041119]; exact w022950 j⟩
  choose P hP hPe using w167635
  let D : v296206 O g n := ⟨D₀, P⟩
  have w675665 : D.v225906 := ⟨w341762, hP⟩
  have w866059 : (D.map (algebraMap O K)).v225906 := ((w284780 O g n D hg w675665).2.2.2.2.2.2 K (algebraMap O K)).1
  have w193190 : E.v463352 (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have w682920 := ((w284780 K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl w866059 w193190
  rw [mul_one] at w682920
  obtain ⟨a, D', -, hD', hs, -⟩ := w549197 O K ι g n M M' D ν _ hg w740289 hM w721173 w675665 w682920
  exact ⟨a, D', hD', hs⟩

theorem w831501 (w436464 : w900437) (w158682 : w953830) (w417674 : w980936)
    (w284780 : w112589) (w549197 : w421479)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (w740289 : IsUnit (small g : O)) {M : v296206 K g n}
    {M' : ι → v296206 K g n} {μ : Kˣ} (hM : M.v225906) (w721173 : M.w220208 M') (a₀ : ι)
    (ha₀ : ∀ p ∈ w767092 g n, (μ : K) ^ p.v668546 * (M' a₀).v493246 p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : v296206 O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.v225906 ∧ (M' a).w644832 μ (D.map (algebraMap O K)) ∧
      M.v463352 (D.map (algebraMap O K)) μ Φ := by
  have hS := w436464.cells.w930249
  obtain ⟨b, ⟨hcs, w573381, Φ₁, hΦ₁, -⟩⟩ := w721173.1 a₀
  obtain ⟨E, Φ₂, w960514, w845739, w952469, -⟩ := (w284780 K g n (M' a₀) hg w573381).2.1 μ
  obtain ⟨E', -, -, w402145, -, -, -, w132773, -⟩ := (hS.w814691 K g (M' a₀).tow569116 w573381.1).2.2.2.2.1 μ
  have w131366 : (M' a₀).tow569116.w644832 μ E.tow569116 := ⟨w845739.1, fun j w => w845739.2 (Sum.inl (j, w))⟩
  have w530810 : E.tow569116.v645707 := by
    rw [w012844 w131366 w402145]
    exact w132773 hcs.2.1
  have w374189 := hS.w814691 K g E.tow569116 w960514.1
  have hchain : v524605 g E.ring E.f :=
    ⟨w530810.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, w374189.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      w799828 ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (w374189.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : v185394 n) ∈ w767092 g n := by
        rw [w767092, Finset.inl_mem_disjSum, w541206.w767092, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := w845739.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have w483853 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : v185394 n) ∈ w767092 g n := by
      rw [w767092, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := w845739.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have w601432 := ((w284780 K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ w573381 hΦ₁).2.2.2 E μ Φ₂ w960514 w952469
  rw [one_mul] at w601432
  obtain ⟨a, D, hD, hDs⟩ := w585389 w436464 w158682 w417674 w284780 w549197 hg w740289
    hM w721173 w960514 w601432 hchain hzw w483853
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := w721173.1 a
  obtain ⟨M'', w805495, w504222, w122819, w506359, -⟩ := (w284780 K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (w284780 K g n (M' a) hg hv').2.2.1 μ _ _ w122819 hDs
  subst heq
  have w682920 := ((w284780 K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ w805495 w504222 w506359
  rw [one_mul] at w682920
  exact ⟨a, D, _, hD, hDs, w682920⟩

end w439130.w705092.w494574.w911996.w412776
