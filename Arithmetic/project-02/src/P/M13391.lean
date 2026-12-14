import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208
open w439130.w705092.w541206
open HahnSeries (single)

variable {K : Type} [Field K]

private theorem w511546 {y : K⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0) (hlt : ∀ m < n, y.coeff m = 0) :
    y ≠ 0 ∧ y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine ⟨hy, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  exact hy (HahnSeries.coeff_order_eq_zero.mp (hlt _ (not_le.mp h)))

private theorem w532035 {k : ℕ} {y : K⸨X⸩} :
    w371391 k y ↔ y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · intro h
    obtain ⟨hy, ho⟩ := w511546 (by rw [h.1]; exact one_ne_zero) h.2
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun n hn => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)

private theorem w558704 {a b : ℕ} {y z : K⸨X⸩} (hy : w371391 a y) (hz : w371391 b z) :
    w371391 (a + b) (y * z) := by
  rw [w532035] at hy hz ⊢
  refine ⟨mul_ne_zero hy.1 hz.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy.1 hz.1, hy.2.1, hz.2.1]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hy.2.2, hz.2.2, one_mul]

private theorem w510329 {a : ℕ} {y : K⸨X⸩} (hy : w371391 a y) (n : ℕ) : w371391 (n * a) (y ^ n) := by
  induction n with
  | zero =>
    simpa using (w532035 (k := 0) (y := (1 : K⸨X⸩))).2
      ⟨one_ne_zero, HahnSeries.order_one, HahnSeries.leadingCoeff_one⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w558704 ih hy

private theorem w181852 (k : ℕ) : w371391 k (single (-(k : ℤ)) (1 : K)) :=
  ⟨by simp, fun n hn => by simp [hn.ne]⟩

private theorem w208320 (hB : w589792) {g : ℕ} {C : w569116 K g} (hC : C.v225906) {y : K⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ n : ℤ, n ≤ 0 → y.coeff n = 0) : y = 0 := by
  rw [((hB K g C hC).1 y).1 hy]
  have hl : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h _ (by omega), zero_smul]
  simp only [hl, finsum_zero]

private theorem w406299 (hE : w715122) {g : ℕ} (hg : 0 < g) {C : w569116 K g} (hC : C.v225906)
    {T : K⸨X⸩} (hT : w371391 1 T) : T ∉ C.ring := by
  intro w146135
  have hcard := ((hE K g C.ring).2 C hC rfl).2.1
  have hempty : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨T ^ k, C.ring.pow_mem w146135 k, ?_⟩
    rw [((w532035.1 (w510329 hT k))).2.1]
    simp
  rw [hempty, Set.encard_empty] at hcard
  exact absurd hcard.symm (by exact_mod_cast hg.ne')

private theorem w150618 (hE : w715122) {g : ℕ} (hg : 0 < g) {C : w569116 K g} (hC : C.v225906)
    (w373821 : C.w839332) : ¬ IsIntegrallyClosed C.ring := by
  obtain ⟨T, hT, w462571⟩ := w373821
  intro hic
  let a : C.ring := ⟨T ^ (2 * g), w462571 _ le_rfl⟩
  let b : C.ring := ⟨T ^ (2 * g + 1), w462571 _ (Nat.le_succ _)⟩
  have hdvd : a ^ (2 * g) ∣ b ^ (2 * g) := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [a, b, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : 2 * g ≠ 0)).1 hdvd
  have hc' : T ^ (2 * g) * T = T ^ (2 * g) * c.1 := by
    have := congrArg Subtype.val hc
    simpa [a, b, pow_succ] using this
  have w404670 : T ^ (2 * g) ≠ 0 := pow_ne_zero _ (w532035.1 hT).1
  have w236722 : T = c.1 := mul_left_cancel₀ w404670 hc'
  exact w406299 hE hg hC hT (w236722 ▸ c.2)

private theorem w264128 (hB : w589792) {g : ℕ} (hg : 0 < g) {C : w569116 K g} (hC : C.v225906)
    (h2g : ((2 * g : ℕ) : K) ≠ 0) (hN : C.v645707) (hdisc : ∀ p ∈ w767092 g, C.c p.1 p.2 = 0) {j : ℕ}
    (hj1 : 2 * g ≤ j) (hj2 : j ≤ 4 * g + 1) : C.f j = single (-(j : ℤ)) 1 := by
  set z := C.f j with hz
  set t : K⸨X⸩ := single (-(j : ℤ)) 1 with ht
  have w172296 : w371391 j z := (hB K g C hC).2.1 j hj1
  set d := z - t with hd
  have hdc : ∀ n : ℤ, n ≤ (4 * g + 2 : ℤ) ^ 2 - j → d.coeff n = 0 := by
    intro n hn
    rw [hd, HahnSeries.coeff_sub]
    rcases lt_trichotomy n (-(j : ℤ)) with hlt | heq | hgt
    · rw [w172296.2 n hlt, (w181852 (K := K) j).2 n hlt, sub_zero]
    · rw [heq, w172296.1, (w181852 (K := K) j).1, sub_self]
    · have hw : (j, n + j) ∈ w767092 g := by
        simp only [w767092, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hj1, hj2⟩, by omega, by omega⟩
      have := hdisc _ hw
      simp only [w569116.c, add_sub_cancel_right] at this
      rw [← hz] at this
      simp [this, ht, hgt.ne']
  by_contra w713276
  have w579870 : d ≠ 0 := sub_ne_zero.mpr w713276
  set Q := ∑ k ∈ Finset.range (2 * g), z ^ k * t ^ (2 * g - 1 - k) with hQ
  have w220495 : ∀ k ∈ Finset.range (2 * g), w371391 ((2 * g - 1) * j) (z ^ k * t ^ (2 * g - 1 - k)) := by
    intro k hk
    have := w558704 (w510329 w172296 k) (w510329 (w181852 (K := K) j) (2 * g - 1 - k))
    have he : k * j + (2 * g - 1 - k) * j = (2 * g - 1) * j := by
      rw [← add_mul]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    rwa [he] at this
  have w070215 : Q ≠ 0 ∧ Q.order = -(((2 * g - 1) * j : ℕ) : ℤ) := by
    apply w511546
    · rw [hQ, HahnSeries.coeff_sum, Finset.sum_congr rfl (fun k hk => (w220495 k hk).1)]
      simpa using h2g
    · intro m hm
      rw [hQ, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k hk => (w220495 k hk).2 m hm)
  have w018644 : C.f (2 * g) ^ j = t ^ (2 * g) := by
    rw [hN.1, ht, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow]
    congr 2
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP : z ^ (2 * g) - C.f (2 * g) ^ j = Q * d := by
    rw [w018644, hQ, hd]
    exact (geom_sum₂_mul z t (2 * g)).symm
  have hmem : z ^ (2 * g) - C.f (2 * g) ^ j ∈ C.ring := by
    have hfm : ∀ i, C.f i ∈ C.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact C.ring.sub_mem (C.ring.pow_mem (hfm j) _) (C.ring.pow_mem (hfm _) _)
  have w227239 : (4 * g + 2 : ℤ) ^ 2 - j < d.order := by
    by_contra h
    exact w579870 (HahnSeries.coeff_order_eq_zero.mp (hdc _ (not_lt.mp h)))
  have w430147 : 0 < (Q * d).order := by
    rw [HahnSeries.order_mul w070215.1 w579870, w070215.2]
    have hj : ((2 * g - 1) * j : ℕ) + j = 2 * g * j := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : 2 * g * j ≤ 2 * g * (4 * g + 1) := Nat.mul_le_mul_left _ hj2
    have hcast : (((2 * g - 1) * j : ℕ) : ℤ) + j ≤ 2 * g * (4 * g + 1) := by exact_mod_cast hj ▸ hle
    nlinarith
  have h0 := w208320 hB hC hmem (fun n hn => by
    rw [hP]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn w430147))
  rw [hP] at h0
  exact mul_ne_zero w070215.1 w579870 h0

private theorem w339406 (hB : w589792) {g : ℕ} (hg : 0 < g) {C : w569116 K g} (hC : C.v225906)
    (w740289 : (small g : K) ≠ 0) (hN : C.v645707) (hdisc : ∀ p ∈ w767092 g, C.c p.1 p.2 = 0) : C.w839332 := by
  have h2g : ((2 * g : ℕ) : K) ≠ 0 := by
    intro h
    apply w740289
    obtain ⟨m, hm⟩ : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    rw [hm, Nat.cast_mul, h, zero_mul]
  refine ⟨single (-1) 1, by simpa using w181852 (K := K) 1, fun j hj => ?_⟩
  rw [HahnSeries.single_pow, one_pow]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj2 : j ≤ 4 * g + 1
    · rw [show j • (-1 : ℤ) = -(j : ℤ) by simp, ← w264128 hB hg hC h2g hN hdisc hj hj2]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · have h1 := ih (j - 2 * g) (by omega) (by omega)
      have h2 : single (-(2 * g : ℕ) : ℤ) (1 : K) ∈ C.ring := by
        rw [← hN.1]
        exact Algebra.subset_adjoin (Set.mem_range_self _)
      have := C.ring.mul_mem h1 h2
      rw [HahnSeries.single_mul_single, one_mul] at this
      convert this using 3
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast [show 2 * g ≤ j by omega]
      ring

private theorem w485065 {g : ℕ} {C C' : w569116 K g} {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hI : C.v463352 C' μ Φ)
    (w373821 : C.w839332) : C'.w839332 := by
  obtain ⟨T, hT, w462571⟩ := w373821
  obtain ⟨hΦ, w633072⟩ := hI
  have hc := hΦ (-((1 : ℕ) : ℤ)) T hT.2
  refine ⟨algebraMap K K⸨X⸩ (μ : K) * Φ T, ⟨?_, fun n hn => ?_⟩, fun j hj => ?_⟩
  · rw [w752861, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.2, hT.1, mul_one,
      smul_eq_mul]
    simp
  · rw [w752861, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.1 n hn, smul_zero]
  · rw [mul_pow, ← map_pow, ← map_pow, ← w633072]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨T ^ j, w462571 j hj, rfl⟩

private theorem w392385 {L : Type} [Field L] (ρ : K →+* L) (T : K⸨X⸩) (j : ℕ) :
    (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    ext n
    simp only [pow_zero, HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul (ρ : K →ₙ+* L)

private theorem w248578 (hB : w589792) {g : ℕ} {C : w569116 K g} (hC : C.v225906) {L : Type} [Field L] (ρ : K →+* L)
    (w373821 : C.w839332) : (C.map ρ).w839332 := by
  obtain ⟨T, hT, w462571⟩ := w373821
  refine ⟨T.map ρ, ⟨by simpa using congrArg ρ hT.1, fun n hn => by simp [hT.2 n hn]⟩, fun j hj => ?_⟩
  rw [← w392385]
  exact ((hB K g C hC).2.2.2.2.2.1 L ρ).2.2.2.1 _ (w462571 j hj)

theorem w305804 : w351026 := by
  intro hS K _ g C hg hC
  exact ⟨w150618 hS.w811665 hg hC,
    fun w740289 hN hdisc => w339406 hS.w814691 hg hC w740289 hN hdisc,
    fun _ _ _ hI w373821 => w485065 hI w373821,
    fun _ _ ρ w373821 => w248578 hS.w814691 hC ρ w373821⟩

end w439130.w705092.w541206.v476208
