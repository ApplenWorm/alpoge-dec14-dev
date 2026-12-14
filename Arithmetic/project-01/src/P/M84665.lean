import P.M46262
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex
open w810138.w645496 (w870640 w231743 v489348)

theorem w822129 {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ} (hn : O.valuation (n : F) = 1) {a b : F}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (h : O.valuation (a - b) < 1) : a = b := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have vb : O.valuation b = 1 := by
    have := congrArg O.valuation hb
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have w277002 : b ≠ 0 := by rintro rfl; simp at vb
  by_contra w713276
  set η := a / b with hη
  have w305028 : η ≠ 1 := fun e => w713276 (by rwa [hη, div_eq_one_iff_eq w277002] at e)
  have w501970 : η ^ n = 1 := by rw [hη, div_pow, ha, hb, div_one]
  have w291148 : O.valuation η = 1 := by rw [hη, map_div₀, va, vb, div_one]
  have v1 : O.valuation (η - 1) < 1 := by
    have : η - 1 = (a - b) / b := by rw [hη]; field_simp
    rw [this, map_div₀, vb, div_one]; exact h
  have w554971 : ∀ i : ℕ, O.valuation (η ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) := by ring
      rw [this]
      refine O.valuation.map_add_lt ?_ v1
      rw [map_mul, w291148, one_mul]; exact ih
  have s0 : ∑ i ∈ Finset.range n, η ^ i = 0 := by
    have := mul_geom_sum η n
    rw [w501970, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 w305028)
  have : ∑ i ∈ Finset.range n, (η ^ i - 1) = -(n : F) := by
    rw [Finset.sum_sub_distrib, s0]; simp
  have h2 := O.valuation.map_sum_lt (s := Finset.range n) (f := fun i => η ^ i - 1) one_ne_zero fun i _ => w554971 i
  rw [this, Valuation.map_neg, hn] at h2
  exact lt_irrefl _ h2

theorem w665817 {F : Type} [Field F] (O : ValuationSubring F) {p n : ℕ} (hp : O.valuation (p : F) < 1)
    (h : p.Coprime n) : O.valuation (n : F) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O n)) (not_lt.1 fun hn => ?_)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e' : (a : F) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 : ∀ (c : ℤ) (x : F), O.valuation x < 1 → O.valuation ((c : F) * x) < 1 := fun c x hx => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O c))) hx
  have := O.valuation.map_add_lt (h1 a _ hp) (h1 b _ hn)
  rw [e', map_one] at this
  exact lt_irrefl _ this

theorem w557412 {n : ℕ} (hn : n ≠ 0) : ex (1 / (n : ℂ)) ^ n = 1 := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [ex, ← Complex.exp_nat_mul]
  have e : (n : ℂ) * (2 * Real.pi * I * (1 / n)) = 2 * Real.pi * I := by field_simp
  rw [e, Complex.exp_two_pi_mul_I]

theorem w521768.v062926 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1) {a : ℂ}
    (ha : a ^ n = 1) : σ a = a := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  refine w822129 O hn (by rw [← map_pow, ha, map_one]) ha (h a ?_ ((O.valuation_le_one_iff _).1 va.le))
  exact (IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (by rw [ha]; exact isIntegral_one)).isAlgebraic

theorem w393418 {h w160042 D1 D2 C w719490 A s : ℝ} (h0 : 0 ≤ h) (w671926 : 0 ≤ w160042) (d1 : 1 ≤ D1) (d2 : 1 ≤ D2) (hC : 0 ≤ C) (hP : 0 ≤ w719490)
    (hA : A = 2 * (w160042 + 1) * (D1 * D2)) (h1 : h ≤ w160042 * D1 * (1 + D2 * s)) (hs : s ≤ C + (h / A + w719490)) :
    h ≤ A * (1 + C + w719490) := by
  have w396367 : 0 < D1 * D2 := by positivity
  have Apos : 0 < A := by rw [hA]; positivity
  have e : A * (h / A) = h := by field_simp
  have q0 : 0 ≤ h / A := by positivity
  have a1 : w160042 * D1 * (1 + D2 * s) ≤ w160042 * D1 * (D2 * (1 + C + (h / A + w719490))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ D2)]
  have a2 : 2 * (w160042 * D1 * (D2 * (1 + C + (h / A + w719490)))) ≤ A * (1 + C + (h / A + w719490)) := by
    have : 0 ≤ D1 * D2 * (1 + C + (h / A + w719490)) := by positivity
    calc _ = 2 * w160042 * (D1 * D2 * (1 + C + (h / A + w719490))) := by ring
      _ ≤ 2 * (w160042 + 1) * (D1 * D2 * (1 + C + (h / A + w719490))) := by nlinarith
      _ = 2 * (w160042 + 1) * (D1 * D2) * (1 + C + (h / A + w719490)) := by ring
      _ = _ := by rw [← hA]
  nlinarith

theorem w514559 : w196864 := by
  intro hQ hG hE hS hD w646797 w489504 hF hL g
  obtain ⟨w064955, p1, hQ⟩ := hQ g
  obtain ⟨M2, p2, hG⟩ := hG g
  obtain ⟨w654583, w042049, hE⟩ := hE g
  obtain ⟨w882884, w182631, hS⟩ := hS g
  refine ⟨16 * w064955 * M2 * w654583 * w882884, by positivity, fun M M0 hM => ?_⟩
  have w120548 : 16 ∣ M := Dvd.dvd.trans ⟨w064955 * M2 * w654583 * w882884, by ring⟩ hM
  have hQ := hQ M M0 (Dvd.dvd.trans ⟨16 * M2 * w654583 * w882884, by ring⟩ hM)
  have lv : v080436 g M := ⟨w120548, hQ, hG M M0 (Dvd.dvd.trans ⟨16 * w064955 * w654583 * w882884, by ring⟩ hM),
    hE M M0 (Dvd.dvd.trans ⟨16 * w064955 * M2 * w882884, by ring⟩ hM)⟩
  obtain ⟨w160042, B, hS⟩ := hS M M0 (Dvd.dvd.trans ⟨16 * w064955 * M2 * w654583, by ring⟩ hM)
  obtain ⟨w930378, hD⟩ := hD
  obtain ⟨c, w489504⟩ := w489504 g M lv
  obtain ⟨C, hC⟩ := exists_nat_ge (∑ p ∈ Finset.range (M + 1), Real.log p)
  refine ⟨2 * ((w160042 + 2 + (B + w930378)) * (c + C + 2)), fun τ k N w660186 ⟨𝔥, w437290, hden⟩ => ?_⟩
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.w344779 τ w660186.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : w814753 M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : w870640 := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (v455516 M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [w660186.2.2.1, w660186.2.2.2 _ _])
  haveI := w660186.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have w466488 : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have w258636 : ∀ i, v455516 M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have w096747 : w231743 M k₀ τ := ⟨w660186.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : v455516 M c' τ i = v455516 M c₀ τ i / v455516 M c₀ τ c' := by
      simp only [v455516]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (w258636 _) (w258636 _)⟩
  set y : w529675 g M → k₀ := fun i => ⟨_, w258636 i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have w966260 : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have w614456 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans w466488
  have w352017 : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have w926680 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have w827369 : W ≤ n := Nat.le_ceil W
  have w231494 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have w570428 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have w807418 : d ≤ n := w466488.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (w160042 + 2 + (B + w930378)) with hP
  have w716020 : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have w260135 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (w160042 + 1) * (d ^ B * d ^ w930378) ≤ P := by
    rw [hP, pow_add n (w160042 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left w807418 _)
    have := Nat.lt_two_pow_self (n := w160042 + 1)
    calc 2 * (w160042 + 1) ≤ 2 ^ (w160042 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left w570428 _
  have w328453 : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) w260135)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have w238084 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((w160042 + 2 + (B + w930378)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) w231494 _
  classical
  rcases w489504 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) w096747 n0
    (fun _ => rfl) w437290 hden (by omega) (by positivity) AP (by omega) w328453 (fun p hp => by
      obtain ⟨hp, w729626⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, w713276⟩ := w646797 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, w729626, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have w335936 : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 w729626
      have w421463 : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (w335936.coprime_dvd_right (Dvd.dvd.trans (by norm_num) w120548)) (w335936.pow_right 2)
      have hz := hI.v062926 (w665817 O hO w421463) (w557412 (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine w713276 (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, w713276, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, w713276, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have w214359 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y w096747 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := w393418 (Height.logHeight_nonneg y) (Nat.cast_nonneg w160042) (one_le_pow₀ w214359) (one_le_pow₀ w214359)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (w160042 + 1) * (d ^ B * d ^ w930378) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have w747348 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have w583709 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have w277002 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have w253539 : y ≠ 0 := fun e => by
      have := congrArg (fun f : w529675 g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, v455516, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y w253539
    refine ⟨by positivity, s / w814753 M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / w814753 M τ c₀ * w814753 M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, v455516, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end w810138.w527224
