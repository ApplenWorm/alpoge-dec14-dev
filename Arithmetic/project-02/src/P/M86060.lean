import P.M83199

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w151119.w117095
open w541206 w541206.v476208 Function

variable {K : Type} [Field K]

private lemma w543267 (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma w415527 {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have w112245 : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have w472461 : y.order = m := le_antisymm hle w112245
  exact ⟨w472461, by rw [HahnSeries.leadingCoeff_eq, w472461, h1]⟩

private lemma w742881 (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (w543267 y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def v891008 (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (w742881 y u) (w742881 z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (w742881 y u)).symm

private lemma v221186 (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    v891008 u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma w810650 {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma w744694 {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, v891008 u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    v891008 u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [w810650 ha, w810650 hb, w810650 ha, w810650 hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma w915022 {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S w658876 : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (w351207 : m ∈ S) (w575453 : m ∉ w658876) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ w658876 → k ≤ m)
    (hw0 : ∀ k ∈ w658876, w k = 0)
    (hw : ∀ k ∉ w658876, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine w415527 (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m w575453).1, smul_eq_mul, mul_comm]
    · intro k hk w815056
      by_cases hak : a k = 0
      · simp [hak]
      by_cases w105152 : k ∈ w658876
      · simp [hw0 k w105152]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak w105152) w815056
      rw [HahnSeries.coeff_smul, (hw k w105152).2 _ (by omega), smul_zero]
    · exact fun h => absurd w351207 h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases w105152 : k ∈ w658876
    · simp [hw0 k w105152]
    have hle := hmax k hk hak w105152
    rw [HahnSeries.coeff_smul, (hw k w105152).2 _ (by omega), smul_zero]

theorem w056804 (cells : v174840) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : w569116 F g) (hC : C.v225906) (hCe : C.v307400) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : w374000 g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ w575226 μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, w472461, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.w930249.w814691
  obtain ⟨w510314, -, -, w930279, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set w110973 := C.map (algebraMap F E) with hCE
  have w239453 : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have w354342 : ∀ y (hy : y ∈ C.ring), v891008 u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := w543267 y
    have hy' : (⟨y, hy⟩ : C.ring) = ∑ k ∈ hS.toFinset, y.coeff (-(k : ℤ)) • ⟨C.f k, hmem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hb]
      rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (fun k hk => by
        simp only [Set.Finite.coe_toFinset, mem_support] at hk ⊢
        intro h0
        exact hk (by rw [h0, zero_smul]))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    rw [v221186, hy', map_sum, w810650 (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [w239453]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have w166132 : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have w751845 : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, v891008 u (w110973.f l * w110973.f m) = u l * u m := fun l m => by
    rw [hCE]
    change v891008 u ((C.f l).map _ * (C.f m).map _) = _
    rw [← w166132, w354342 _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have w313712 : v891008 u 1 = 1 := by
    conv_lhs => rw [← w751845]
    rw [w354342 _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : w110973.ring, v891008 u (x.1 * y.1) = v891008 u x.1 * v891008 u y.1 := by
    intro x y
    have hx := ((basis E g w110973 w510314).1 x.1).1 x.2
    have hy := ((basis E g w110973 w510314).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact w744694 hgen (by rw [Set.Finite.coe_toFinset (w543267 x.1)])
      (by rw [Set.Finite.coe_toFinset (w543267 y.1)])
  let w509575 : w110973.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => v891008 u f.1
      map_one' := w313712
      map_mul' := hmul
      map_zero' := map_zero (v891008 u)
      map_add' := fun x y => map_add (v891008 u) x.1 y.1
      commutes' := fun r => by
        change v891008 u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, w313712] }
  have w153145 : ∀ f : w110973.ring, w509575 f = v891008 u f.1 := fun f => rfl
  have w152926 : ∀ k ∈ C.w658876, w110973.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have w715245 : ∀ k ∉ C.w658876, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    w415527 one_ne_zero (by simpa using hC.w730648 k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [w569116.c] using this
  have w784867 : ∀ k ∉ C.w658876, (w110973.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (w110973.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(w715245 k hk).1, (w715245 k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(w715245 k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.w658876, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.w658876, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := w472461 ⟨C.f k, hmem k⟩
      simp only [(w715245 k hk).1, (w715245 k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have w451795 : ∀ f : w110973.ring, (w509575 f).order = f.1.order ∧
      (w509575 f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [w153145, Units.val_mk0]
    by_cases w029106 : f.1 = 0
    · rw [w029106, map_zero]
      simp
    set S := (w543267 f.1).toFinset
    have w760918 : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • w110973.f k := by
      rw [← w810650 w760918]
      exact ((basis E g w110973 w510314).1 f.1).1 f.2
    have w006292 : v891008 u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [v221186, w810650 w760918]
    set T := S.filter fun k => k ∉ C.w658876
    have hT : T.Nonempty := by
      by_contra hT
      apply w029106
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases w105152 : k ∈ C.w658876
      · rw [w152926 k w105152, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, w105152⟩⟩ hT
    have w459353 := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := w459353.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.w658876 → k ≤ T.max' hT := fun k hk _ w105152 =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, w105152⟩)
    obtain ⟨h1, h2⟩ := w915022 one_ne_zero hm w459353.1 w459353.2 hmax w152926 w784867
    obtain ⟨h3, h4⟩ := w915022 hμ hm w459353.1 w459353.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [w006292, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, w466334⟩ := (cells.w793905 E g w110973 (Units.mk0 μ hμ) w510314).2.2 w509575 w451795
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := w466334 ⟨f.1.map (algebraMap F E), w930279 _ f.2⟩
  rw [w153145] at h
  rw [← h, w354342 _ f.2]

end w439130.w705092.w151119.w117095
