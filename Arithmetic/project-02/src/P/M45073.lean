import P.M30599

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206 v476208 Cone

variable {g n : ℕ}

private theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] (M : v296206 R g n) (ρ : R →+* R') :
    (M.map ρ).v493246 = ρ ∘ M.v493246 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem w631135 (hg : 0 < g) {p : v185394 n} (hp : p ∈ w767092 g n) : p ∈ w740608 g n := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [w767092, w740608, Finset.inl_mem_disjSum, w541206.w767092, w541206.w740608, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · simp only [w767092, w740608, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hp ⊢
    omega

private theorem w503093 (hg : 0 < g) {p : v185394 n} (hp : p ∈ w767092 g n) : 0 < p.v668546 := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · simp only [w767092, Finset.inl_mem_disjSum, w541206.w767092, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [v185394.v668546, Sum.elim_inl]
    omega
  · simp only [w767092, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and] at hp
    simp only [v185394.v668546, Sum.elim_inr]
    omega

private theorem w011185 (w482950 : w589792) (hML : w112589) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] {M : v296206 R g n} {S : Finset ℕ} (hM : M.w232148 S) (ρ : R →+* R') : (M.map ρ).w232148 S := by
  obtain ⟨-, -, -, -, -, w428092, -⟩ := w482950 R g M.tow569116 hM.1.1
  obtain ⟨w573381, -, hn, -⟩ := w428092 R' ρ
  refine ⟨⟨w573381, fun j w hw => ?_, hn hM.1.2.2.1, hM.1.2.2.2⟩, ((hML R g n M hg hM.2).2.2.2.2.2.2 R' ρ).1⟩
  change ρ (M.c j w) = 0
  rw [hM.1.2.1 j w hw, map_zero]

private theorem w317269 (w482950 : w589792) (hML : w112589) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → v185394 n} {cell : Fin Q.r → Finset ℕ} (hd : w012522 g n S₀ Q co cell) {F E : Type} [Field F]
    [Field E] [CharZero E] [Algebra F E] {M : v296206 F g n} (hM : M.w232148 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.w652623 (algebraMap F E ∘ M.v493246 ∘ co) v a) :
    a ≠ 0 ∧ ∃ (D : v296206 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.v225906 ∧ D.v645707 ∧
      (M.map (algebraMap F E)).v463352 D 1 Ψ ∧ ∀ p ∈ w767092 g n, v (D.v493246 p) ≤ v a ^ p.v668546.toNat := by
  obtain ⟨ha0, z, hz, w706942⟩ := ha
  refine ⟨ha0, ?_⟩
  have w601432 := w011185 w482950 hML hg hM (algebraMap F E)
  have hx : algebraMap F E ∘ M.v493246 ∘ co = (M.map (algebraMap F E)).v493246 ∘ co := by
    rw [w919503]
    rfl
  rw [hx] at hz
  obtain ⟨b, D, w050337, hDz⟩ := (hd.w382262 E (M.map (algebraMap F E)) w601432 z).1 hz
  obtain ⟨⟨-, w547519, -⟩, w675665, Ψ, hiso, -⟩ := w050337
  refine ⟨D, Ψ, w675665, w547519, hiso, fun p hp => ?_⟩
  have hpr : p ∈ Set.range co := by
    rw [hd.box.1]
    exact Finset.mem_coe.mpr (w631135 hg hp)
  obtain ⟨q, rfl⟩ := hpr
  have hle := w706942 q ((hd.box.2.2 q).2 hp)
  rw [← hDz, hd.box.2.1 q] at hle
  rw [← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (w503093 hg hp).le]
  exact hle

private theorem w984980 (hS : v754175) (hg : 0 < g) {F E : Type} [Field F] [Field E]
    [CharZero E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {M : v296206 F g n}
    (hdisc : ∀ (D : v296206 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), D.v225906 →
      (M.map (algebraMap F E)).v463352 D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) →
          ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v ι μ)
    {D : v296206 E g n} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.v225906) (w547519 : D.v645707)
    (w682920 : (M.map (algebraMap F E)).v463352 D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (w046396 : ∀ p ∈ w767092 g n, v (D.v493246 p) ≤ v a ^ p.v668546.toNat) :
    ((∀ m : ℕ, v m = m) → ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, w890153, -⟩ := hS.w814691 E g D.tow569116 hD.1
  obtain ⟨D', Θ, w630283, hDs, -, -, -, w487911, -⟩ := w890153 (Units.mk0 a ha)⁻¹
  have w639332 : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have w171581 : ∀ p ∈ w541206.w767092 g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := w046396 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    change v (D.c p.1 p.2) ≤ v a ^ p.2.toNat at h
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [w639332, map_mul, map_pow] at h
    have w462571 : 0 < v a ^ m := pow_pos hva _
    nlinarith
  have w107972 : ∀ i, ∀ j ∈ Set.Icc (2 * g) (4 * g), v (D.val i j) ≤ v a ^ j := by
    intro i j hj
    have hmem : (Sum.inr (i, j) : v185394 n) ∈ w767092 g n := by
      simp only [w767092, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, true_and]
      exact ⟨hj.1, by have := hj.2; omega⟩
    have h := w046396 _ hmem
    change v (D.val i j) ≤ v a ^ ((j : ℤ)).toNat at h
    rwa [Int.toNat_natCast] at h
  have hch := hS.w033829 E v g D' hg w630283 (w487911 w547519) w171581
  have w387345 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun w573381 => ?_, fun w573381 => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have w291978 : v (2 : E) = 2 := by simpa using w573381 2
    have w118537 : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, w291978]
    have hK1 : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    refine hdisc D Ψ _ v hD w682920 (inv_ne_zero (mul_ne_zero ha hK)) fun j hj => ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).1 fun m hm => by rw [w573381]; exact_mod_cast hm
      have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
          (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
        rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
          inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
      rw [w639332, heq, map_mul, map_inv₀, map_pow, w118537, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hb
    · have h := w107972 i j hj
      rw [map_mul, map_pow, map_inv₀, map_mul, w118537, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, mul_pow]
      calc v (D.val i j) ≤ v a ^ j := h
        _ = v a ^ j * 1 := (mul_one _).symm
        _ ≤ v a ^ j * (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by positivity)
  · have hs1 : v (small g : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) w573381
    refine hdisc D Ψ _ v hD w682920 (mul_ne_zero (pow_ne_zero 2 w387345) (inv_ne_zero ha)) fun j hj =>
      ⟨fun w => ?_, fun i => ?_⟩
    · have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      have hb := (hch j hj' w).2 w573381
      have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha),
          one_mul]
      rw [w639332, heq, map_mul, map_pow, mul_comm]
      exact hb
    · have h := w107972 i j hj
      rw [map_mul, map_pow, map_mul, map_pow, map_inv₀, mul_pow, inv_pow, mul_assoc]
      have h1 : (v a ^ j)⁻¹ * v (D.val i j) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact h
      have h2 : (v (small g : E) ^ 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (v.nonneg _) hs1)
      exact (mul_le_mul h2 h1 (by positivity) zero_le_one).trans_eq (one_mul 1)

private theorem w646200 {E : Type} [Field E] (v : InfinitePlace E) (m : ℕ) : v m = m := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem w558128 {E : Type} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w m)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w m) = -(finrank ℚ E * Real.log m) := by
  have hx : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfin : (Function.mulSupport fun w : FinitePlace E => w m).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w m)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (m : E) = algebraMap ℚ E (m : ℚ) := by simp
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
  intro hE hML htable w926297 w392376 g n r ε B hg w317217 F _ _ hr A χ S hA hχ w418967
  obtain ⟨M, hMf, hMg, w245098, hdisc⟩ := w392376 F g n A χ hg hA hχ
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := w317217 M.w658876 ⟨hMf.1.1.card, hMf.1.1.range⟩
  have w167635 : Q.w884527 (M.v493246 ∘ co) := ((htable g n M.w658876 Q co cell hg hdesc F).1 M hMf).1.2 hMg
  have hoff : Q.w085875 (M.v493246 ∘ co) (S : Set (FinitePlace F)) :=
    w926297 g n M.w658876 Q co cell hg hdesc F M S hMf fun w hw => w245098 w (w418967 w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (M.v493246 ∘ co) S w167635 S.finite_toSet hoff
  have w482950 := hE.cells.w930249.w814691
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, w547519, w682920, w046396⟩ := w317269 w482950 hML hg hdesc hMf v.1 (a v) (ha v)
    exact (w984980 hE.cells.w930249 hg (hdisc E) hD w547519 w682920 v.1 ha0 w046396).1
      (w646200 v)
  have w630504 : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, w547519, w682920, w046396⟩ := w317269 w482950 hML hg hdesc hMf v.1 (b v) (hb v)
    exact (w984980 hE.cells.w930249 hg (hdisc E) hD w547519 w682920 v.1 ha0 w046396).2
      fun x y => FinitePlace.add_le v x y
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
    rw [finsum_sub_distrib (hsupp.subset fun v w573381 => right_ne_zero_of_mul w573381) w759049, ← mul_finsum, w728137]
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

end w439130.w705092.w494574.w911996
