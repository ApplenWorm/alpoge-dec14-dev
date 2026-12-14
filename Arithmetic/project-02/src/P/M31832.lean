import P.M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208

variable {K : Type} [Field K]

private theorem w263079 {x : K⸨X⸩} {M : ℤ} (h : ∀ m < M, x.coeff m = 0) :
    (M : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj => h j (by exact_mod_cast hj)

private theorem w275182 {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : w575226 μ Φ) (y : K⸨X⸩) :
    (Φ y).orderTop = y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have hc : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (Units.ne_zero _) ?_
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hy
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
  exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (w263079 h.1)

private theorem w041617 {x : K⸨X⸩} (h : ∀ M : ℤ, (M : WithTop ℤ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  have h' := h (x.order + 1)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h'
  have h'' : x.order + 1 ≤ x.order := by exact_mod_cast h'
  omega

private theorem w668739 (n : ℤ) : (single n (1 : K) : K⸨X⸩) = single 1 1 ^ n := by
  have hpos : ∀ k : ℕ, (single (k : ℤ) (1 : K) : K⸨X⸩) = single 1 1 ^ k := fun k => by
    rw [HahnSeries.single_pow]
    simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hpos]
  · rw [zpow_neg, zpow_natCast, ← hpos]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single]
    simp

private theorem w538509 {k : ℕ} {y : K⸨X⸩} (hy : w371391 k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hc : y.coeff (-(k : ℤ)) ≠ 0 := by
    rw [hy.1]
    exact one_ne_zero
  have hy0 : y ≠ 0 := fun h => hc (by simp [h])
  have ho : y.order = -(k : ℤ) :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ((HahnSeries.le_order_iff_forall hy0).2 hy.2)
  refine ⟨hy0, ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, hy.1]

private theorem w649589 {u : K⸨X⸩} {c : K} (h1 : u.order = 1) (h2 : u.leadingCoeff = c) :
    u.coeff 1 = c ∧ ∀ n < 1, u.coeff n = 0 := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h1]; exact hn)⟩
  have h := HahnSeries.leadingCoeff_eq (x := u)
  rw [h1] at h
  rw [← h, h2]

private theorem w435568 {Θ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΘ : w575226 (1 : Kˣ) Θ) (z : K⸨X⸩) (M : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → K), (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • Θ (single 1 1) ^ n).orderTop := by
  obtain ⟨y, rfl⟩ : ∃ y, z = Θ y := ⟨Θ.symm z, by simp⟩
  refine ⟨Finset.Ico y.order M, fun n => y.coeff n, ?_⟩
  have e : Θ y - ∑ n ∈ Finset.Ico y.order M, y.coeff n • Θ (single 1 1) ^ n =
      Θ (y - ∑ n ∈ Finset.Ico y.order M, single n (y.coeff n)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_zpow₀, ← w668739, ← w825002]
    congr 1
    ext m
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [e]
  refine w263079 (hΘ M _ fun m hm => ?_).1
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hmem : m ∈ Finset.Ico y.order M
  · rw [Finset.sum_eq_single_of_mem m hmem]
    · simp
    · intro n _ hn
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm hn
  · rw [Finset.sum_eq_zero, sub_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hmem
      by_contra hle
      exact absurd (hmem (not_lt.1 hle)) (not_le.2 hm)
    · intro n hn
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hn) hmem

private theorem w872628 (x y q : K⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (s : Finset ℤ) (c : ℤ → K) (E E' : ℕ)
    (hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E) :
    x ^ E' * y ^ E * q - ∑ n ∈ s, c n • (x ^ (n + E').toNat * y ^ ((E : ℤ) - n).toNat) =
      x ^ E' * y ^ E * (q - ∑ n ∈ s, c n • (x * y⁻¹) ^ n) := by
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := hs n hn
  have e1 : x ^ (n + E').toNat = x ^ (n + E') := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : y ^ ((E : ℤ) - n).toNat = y ^ ((E : ℤ) - n) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [w075639, w075639, e1, e2, zpow_add₀ hx, zpow_sub₀ hy, mul_zpow, inv_zpow,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

private theorem w789601 (A : Subalgebra K K⸨X⸩) (ψ₁ ψ₂ : A →ₐ[K] K⸨X⸩)
    (h₁ : ∀ z, (ψ₁ z).orderTop = (z : K⸨X⸩).orderTop) (h₂ : ∀ z, (ψ₂ z).orderTop = (z : K⸨X⸩).orderTop)
    (a b : A) (ha : (a : K⸨X⸩) ≠ 0) (hb : (b : K⸨X⸩) ≠ 0) (hab : ψ₁ a * ψ₂ b = ψ₂ a * ψ₁ b)
    (w018976 : ∀ (z : K⸨X⸩) (M : ℤ), ∃ (s : Finset ℤ) (c : ℤ → K),
      (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop) :
    ψ₁ = ψ₂ := by
  have w713276 : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ z : A, (z : K⸨X⸩) ≠ 0 → ψ z ≠ 0 := fun ψ hψ z hz h0 => by
    have h := hψ z
    rw [h0, HahnSeries.orderTop_zero] at h
    exact hz (HahnSeries.orderTop_eq_top.1 h.symm)
  have key : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ (z : A) (s : Finset ℤ) (c : ℤ → K) (M : ℤ),
      (M : WithTop ℤ) ≤ ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop →
      (M : WithTop ℤ) ≤ (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n).orderTop := by
    intro ψ hψ z s c M hM
    set E : ℕ := s.sup fun n => n.toNat
    set E' : ℕ := s.sup fun n => (-n).toNat
    have hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E := fun n hn => by
      have h1 : (-n).toNat ≤ E' := Finset.le_sup (f := fun n : ℤ => (-n).toNat) hn
      have h2 : n.toNat ≤ E := Finset.le_sup (f := fun n : ℤ => n.toNat) hn
      omega
    set w : A := a ^ E' * b ^ E * z - ∑ n ∈ s, c n • (a ^ (n + E').toNat * b ^ ((E : ℤ) - n).toNat) with w381514
    have w293929 := w713276 ψ hψ a ha
    have w022619 := w713276 ψ hψ b hb
    have e1 : (w : K⸨X⸩) = (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E *
        ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n) := by
      rw [← w872628 _ _ _ ha hb s c E E' hs, w381514]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
      rw [Algebra.smul_def, w075639]
    have e2 : ψ w = ψ a ^ E' * ψ b ^ E * (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n) := by
      rw [← w872628 _ _ _ w293929 w022619 s c E E' hs, w381514]
      simp only [map_sub, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, map_pow, map_pow, w075639]
    set r := (z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n
    set r' := ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n
    by_cases hr' : r' = 0
    · rw [hr', HahnSeries.orderTop_zero]
      exact le_top
    have hD : (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have hD' : ψ a ^ E' * ψ b ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ w293929) (pow_ne_zero _ w022619)
    have hw' : ψ w ≠ 0 := by
      rw [e2]
      exact mul_ne_zero hD' hr'
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      intro h
      apply hw'
      have w030870 : w = 0 := Subtype.ext h
      rw [w030870, map_zero]
    have hr : r ≠ 0 := by
      intro h
      apply hw0
      rw [e1, h, mul_zero]
    have hwo : (ψ w).order = (w : K⸨X⸩).order := by
      have h := hψ w
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw', ← HahnSeries.order_eq_orderTop_of_ne_zero hw0] at h
      exact_mod_cast h
    have w767005 : (ψ a ^ E' * ψ b ^ E).order = ((a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E).order := by
      have h := hψ (a ^ E' * b ^ E)
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hD', ← HahnSeries.order_eq_orderTop_of_ne_zero hD] at h
      exact_mod_cast h
    rw [e2, e1, HahnSeries.order_mul hD' hr', HahnSeries.order_mul hD hr, w767005] at hwo
    have hro : r'.order = r.order := by omega
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr'] 
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr] at hM
    rw [hro]
    exact hM
  refine AlgHom.ext fun z => ?_
  have w271206 := w713276 ψ₁ h₁ b hb
  have w772763 := w713276 ψ₂ h₂ b hb
  have hτ : ψ₁ a * (ψ₁ b)⁻¹ = ψ₂ a * (ψ₂ b)⁻¹ := by
    field_simp
    linear_combination hab
  apply sub_eq_zero.1
  apply w041617
  intro M
  obtain ⟨s, c, hM⟩ := w018976 z M
  have w456038 := key ψ₁ h₁ z s c M hM
  have w475049 := key ψ₂ h₂ z s c M hM
  rw [hτ] at w456038
  have h := (HahnSeries.addVal ℤ K).map_sub (ψ₁ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
    (ψ₂ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
  simp only [HahnSeries.addVal_apply, sub_sub_sub_cancel_right] at h
  exact le_trans (le_min w456038 w475049) h

private theorem v003604 {A : Subalgebra K K⸨X⸩} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} {x : K⸨X⸩} :
    x ∈ A.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm x ∈ A := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

private theorem w256506 (hS : v754175) {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : w575226 μ Φ) :
    w575226 μ⁻¹ Φ.symm :=
  (((hS.w700253 K).2 μ).2 Φ hΦ).1

private theorem w952453 (hS : v754175) {μ ν : Kˣ} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : w575226 μ Φ)
    (hΨ : w575226 ν Ψ) : w575226 (μ * ν) (Φ.trans Ψ) :=
  (((hS.w700253 K).2 μ).2 Φ hΦ).2.1 ν Ψ hΨ

private theorem w945979 (hS : v754175) {g : ℕ} {C : w569116 K g} (hC : C.v225906) {μ : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : w575226 μ Φ) : ∃ C' : w569116 K g, C'.v225906 ∧ C'.v307400 ∧ C.v463352 C' μ Φ := by
  obtain ⟨hneg, w473837, -⟩ := (hS.w811665 K g C.ring).2 C hC rfl
  have w472461 : ∀ f : K⸨X⸩, (Φ f).order = f.order := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · have h := w275182 hΦ f
      have hf' : Φ f ≠ 0 := by simpa using hf
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf', ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h
      exact_mod_cast h
  have hmem : ∀ y, y ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm y ∈ C.ring := fun y => v003604
  have h1 : ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≤ 0 := by
    intro f hf
    have h := hneg _ ((hmem f).1 hf)
    rwa [← w472461, AlgEquiv.apply_symm_apply] at h
  have h2 : {k : ℕ | ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≠ -k}.encard = g := by
    convert w473837 using 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' := h (Φ f) ((hmem _).2 (by simpa using hf))
      rwa [w472461] at h'
    · intro h f hf
      have h' := h _ ((hmem f).1 hf)
      rwa [← w472461, AlgEquiv.apply_symm_apply] at h'
  obtain ⟨C', w573381, he, hr⟩ := (hS.w811665 K g (C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩))).1 h1 h2
  exact ⟨C', w573381, he, hΦ, hr.symm⟩

private theorem w907055 (hS : v754175) (hN : v092584) {g : ℕ} {C : w569116 K g} (hC : C.v225906) {μ : Kˣ}
    (hg : 0 < g) (w740289 : (small g : K) ≠ 0) {C' : w569116 K g} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hΦ : C.v463352 C' μ Φ) (hΨ : C.v463352 C' μ Ψ) : Φ = Ψ := by
  have hu : IsUnit (small g : K) := w740289.isUnit
  obtain ⟨D, w675665, w739702, -, hD⟩ := w945979 hS hC (hS.w700253 K).1
  obtain ⟨-, ⟨b, D', ⟨⟨-, w630283, -, Θ, hΘ, -⟩, w487911, -⟩, w885928⟩, -⟩ := hN K g D hg hu w675665 w739702
  have w804327 : ∀ x, x ∈ D'.ring ↔ Θ.symm x ∈ C.ring := fun x => by
    rw [← hΘ.2, v003604, ← hD, v003604]
    rfl
  have w656183 : ∀ y, Φ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΦ.2, v003604, AlgEquiv.symm_apply_apply]
  have w561095 : ∀ y, Ψ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΨ.2, v003604, AlgEquiv.symm_apply_apply]
  set χ := Θ.symm.trans ((Φ.trans Ψ.symm).trans Θ) with w153302
  have hχ : w575226 1 χ := by
    have h := w952453 hS (w256506 hS hΘ.1)
      (w952453 hS (w952453 hS hΦ.1 (w256506 hS hΨ.1)) hΘ.1)
    simpa using h
  have w712017 : D'.ring.map (χ : K⸨X⸩ →ₐ[K] K⸨X⸩) = D'.ring := by
    ext x
    rw [v003604, w804327, w804327]
    have h := w656183 (Φ.symm (Ψ (Θ.symm x)))
    rw [AlgEquiv.apply_symm_apply, w561095] at h
    simpa [w153302] using h.symm
  obtain ⟨-, w366450⟩ := (hN K g D' hg hu w630283 w885928).2.2 D' χ w487911 w630283 w487911 rfl ⟨hχ, w712017⟩
  refine AlgEquiv.ext fun y => ?_
  have h := DFunLike.congr_fun w366450 (Θ y)
  simp only [w153302, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.coe_refl, id_eq] at h
  have h' := Θ.injective h
  rw [AlgEquiv.symm_apply_eq] at h'
  exact h'

private theorem w586129 (hS : v754175) {g : ℕ} {C : w569116 K g} (hC : C.v225906) {μ : Kˣ}
    (ι : C.ring →ₐ[K] K⸨X⸩)
    (hι : ∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) :
    ∃ Φ, w575226 μ Φ ∧ ∀ f, ι f = Φ f.1 := by
  have w295639 := (hS.w814691 K g C hC).2.1
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  set a : C.ring := ⟨C.f (2 * g), hmem _⟩ with ha
  set b : C.ring := ⟨C.f (2 * g + 1), hmem _⟩ with hb
  obtain ⟨ha0, hao, w789970⟩ := w538509 (w295639 (2 * g) le_rfl)
  obtain ⟨w055743, hbo, hbl⟩ := w538509 (w295639 (2 * g + 1) (by omega))
  have w045815 : ∀ f : C.ring, f.1 ≠ 0 → ι f ≠ 0 := fun f hf h0 => by
    have h := (hι f).2
    rw [h0, HahnSeries.leadingCoeff_zero] at h
    exact mul_ne_zero (zpow_ne_zero _ μ.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 hf) h.symm
  have w864971 : ∀ f : C.ring, (ι f).orderTop = f.1.orderTop := fun f => by
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      simp [this]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero (w045815 f hf),
        (hι f).1]
  have w419773 := w045815 a ha0
  have w451495 := w045815 b w055743
  set t := (a : K⸨X⸩) * (b : K⸨X⸩)⁻¹ with ht
  set t' := ι a * (ι b)⁻¹ with ht'
  have w846707 : t ≠ 0 := mul_ne_zero ha0 (inv_ne_zero w055743)
  have w758230 : t' ≠ 0 := mul_ne_zero w419773 (inv_ne_zero w451495)
  have w802162 : t * b = a := inv_mul_cancel_right₀ w055743 _
  have w451672 : t' * ι b = ι a := inv_mul_cancel_right₀ w451495 _
  have hto : t.order = 1 := by
    have h := HahnSeries.order_mul w846707 w055743
    rw [w802162, hao, hbo] at h
    push_cast at h
    omega
  have w326185 : t.leadingCoeff = 1 := by
    have h := HahnSeries.leadingCoeff_mul t (b : K⸨X⸩)
    rw [w802162, w789970, hbl, mul_one] at h
    exact h.symm
  have w031917 : t'.order = 1 := by
    have h := HahnSeries.order_mul w758230 w451495
    rw [w451672, (hι a).1, (hι b).1, hao, hbo] at h
    push_cast at h
    omega
  have w670855 : t'.leadingCoeff = μ := by
    have h := HahnSeries.leadingCoeff_mul t' (ι b)
    rw [w451672, (hι a).2, (hι b).2, hao, hbo, w789970, hbl, mul_one, mul_one] at h
    have hμ : (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ μ.ne_zero
    have e : (μ : K) ^ (-((2 * g : ℕ) : ℤ)) = (μ : K) * (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ μ.ne_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact (mul_right_cancel₀ hμ h).symm
  obtain ⟨w038255, w342257⟩ := w649589 hto w326185
  obtain ⟨w830572, w812060⟩ := w649589 w031917 w670855
  obtain ⟨Θ, hΘ, w923935⟩ := (hS.w168787 K 1 t (by simpa using w038255) w342257).exists
  obtain ⟨Ψ, hΨ, w613564⟩ := (hS.w168787 K μ t' w830572 w812060).exists
  have hΦ : w575226 μ (Θ.symm.trans Ψ) := by
    simpa using w952453 hS (w256506 hS hΘ) hΨ
  refine ⟨Θ.symm.trans Ψ, hΦ, ?_⟩
  have w765527 : (Θ.symm.trans Ψ) t = t' := by
    rw [AlgEquiv.trans_apply, ← w923935, AlgEquiv.symm_apply_apply, w613564]
  have w181837 : (Θ.symm.trans Ψ) (b : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 w055743
  have hab : ι a * (Θ.symm.trans Ψ) b = (Θ.symm.trans Ψ) a * ι b := by
    rw [ht, map_mul, map_inv₀, ht'] at w765527
    field_simp at w765527
    linear_combination -w765527
  have h := w789601 C.ring ι (((Θ.symm.trans Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : K⸨X⸩ →ₐ[K] K⸨X⸩).comp C.ring.val)
    w864971 (fun z => by simpa using w275182 hΦ z) a b ha0 w055743 (by simpa using hab)
    (fun z M => by simpa [w923935] using w435568 hΘ z M)
  intro f
  simpa using DFunLike.congr_fun h f

theorem w308907 : w371040 := by
  intro hS hN K _ g C μ hC
  exact ⟨fun C' Φ Ψ hg hs hΦ hΨ => w907055 hS hN hC hg hs hΦ hΨ,
    fun Φ hΦ => w945979 hS hC hΦ, fun ι hι => w586129 hS hC ι hι⟩

end w439130.w705092.w541206.v476208
