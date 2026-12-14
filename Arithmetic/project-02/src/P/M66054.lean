import P.M31198

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w541206.w911996
open v476208 Cone

private theorem w360944 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : w569116 R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).v812463 co = ρ ∘ C.v812463 co := rfl

private theorem w011185 (w482950 : w589792) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : w569116 R g}
    {S : Finset ℕ} (hC : C.w232148 S) (ρ : R →+* R') : (C.map ρ).w232148 S := by
  obtain ⟨-, -, -, -, -, w428092, -⟩ := w482950 R g C hC.1
  obtain ⟨w573381, -, hn, -⟩ := w428092 R' ρ
  refine ⟨w573381, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem w522891 {g : ℕ} (w482950 : w589792) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : w012522 g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : w569116 F g} (hC : C.w232148 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.w652623 (algebraMap F E ∘ C.v812463 co) v a) :
    a ≠ 0 ∧ ∃ (D : w569116 E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.v225906 ∧ D.v645707 ∧ (C.map (algebraMap F E)).v463352 D 1 Ψ ∧
      ∀ p ∈ w767092 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, w706942⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := w011185 w482950 hC (algebraMap F E)
  rw [← w360944] at hz
  obtain ⟨b, D, w050337, hDz⟩ := (hd.w382262 E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, w675665, -, Φ', hiso, -⟩, w547519, -⟩ := w050337
  refine ⟨D, Φ', w675665, w547519, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [w767092, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ w740608 g := by
    simp only [w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have w146431 : q ∈ Q.w739387 := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := w706942 q w146431
  rw [← hDz, hwt] at hle
  have hD : D.v812463 co q = D.c p.1 p.2 := by simp only [w569116.v812463, hq]
  rw [hD] at hle
  rw [← map_pow]
  have w462571 : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [w462571] at hle

private theorem w723083 (w521530 : v174840) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : w569116 F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.v225906) (hΦ : w575226 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : w569116 E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.v225906)
    (w547519 : D.v645707) (hCD : (C.map (algebraMap F E)).v463352 D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (w046396 : ∀ p ∈ w767092 g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, w890153, -⟩ := w521530.w930249.w814691 E g D hD
  obtain ⟨D', Θ, w630283, hDs, -, -, -, w487911, -⟩ := w890153 (Units.mk0 a ha)⁻¹
  have w639332 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have w171581 : ∀ p ∈ w767092 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := w046396 p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [w639332, map_mul, map_pow] at h
    have w462571 : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := w521530.w930249.w033829 E v g D' hg w630283 (w487911 w547519) w171581
  have w387345 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun w573381 => ?_, fun w573381 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have w291978 : v (2 : E) = 2 := by simpa using w573381 2
    have w118537 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, w291978]
    refine w521530.w047831 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [w573381]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [w639332, heq, map_mul, map_inv₀, map_pow, w118537, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine w521530.w047831 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 w387345) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 w573381
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [w639332, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem w646200 {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem w558128 {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w n)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w n) = -(finrank ℚ E * Real.log n) := by
  have hx : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace E => w n).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w n)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (n : E) = algebraMap ℚ E (n : ℚ) := by simp
  rw [hq, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_pow, Real.log_pow, Nat.abs_cast]

private theorem w508598 (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem w033836 : w713172 := by
  intro w521530 _ w728935 w926297 g r ε B hg w317217 F _ _ hr A S hA w418967
  obtain ⟨C, Φ, w553929, hCe, w177481, w742565, hΦ, hAC, w245098⟩ := w521530.w513182 F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := w317217 C.w658876 ⟨w553929.card, w553929.range⟩
  have w365541 : C.w232148 C.w658876 := ⟨w553929, hCe, w177481, rfl⟩
  have w167635 : Q.w884527 (C.v812463 co) := ((w728935 g C.w658876 Q co cell hg hdesc F).1 C w365541).1.2 w742565
  have hoff : Q.w085875 (C.v812463 co) (S : Set (FinitePlace F)) :=
    w926297 g C.w658876 Q co cell hg hdesc F C S w365541 fun w hw => w245098 w (w418967 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.v812463 co) S w167635 S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, w547519, hCD, w046396⟩ := w522891 w521530.w930249.w814691 hdesc w365541 v.1 (a v) (ha v)
    exact (w723083 w521530 hg w553929 hΦ hAC hD w547519 hCD v.1 ha0 w046396).1 (w646200 v)
  have w630504 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, w547519, hCD, w046396⟩ := w522891 w521530.w930249.w814691 hdesc w365541 v.1 (b v) (hb v)
    exact (w723083 w521530 hg w553929 hΦ hAC hD w547519 hCD v.1 ha0 w046396).2 fun x y => FinitePlace.add_le v x y
  have w387345 : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have w542649 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 w387345
  obtain ⟨hsupp, w728137⟩ := w558128 (E := E) w387345
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have w055743 : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have w332802 : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 w542649
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have w913212 : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have w291978 : v (2 : E) = 2 := by simpa using w646200 v 2
    rw [map_inv₀, map_mul, map_pow, w291978, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have w931515 : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (w332802 v) 2).ne' (inv_pos.2 (w055743 v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have w759049 : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v w573381 => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at w573381 ⊢
    intro h
    exact w573381 (by rw [h, Real.log_one])
  have w828175 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w752375 : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [w913212, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, w828175]
    ring
  have w495274 : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [w931515]
    rw [finsum_sub_distrib (hsupp.subset fun v w573381 => right_ne_zero_of_mul w573381) w759049, ← mul_finsum,
      w728137]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 w387345)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (w508598 g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, w630504, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport w542649)).subset fun v w573381 => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at w573381 ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply w573381
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [w752375, w495274]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end w439130.w705092.w541206.w911996
