import P.M82773
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w801913
open IntermediateField Polynomial
noncomputable section
variable {k F Ω Ω' : Type} [Field k] [Field F] [Field Ω] [Field Ω'] {O : ValuationSubring Ω}

theorem v759039 (O : ValuationSubring Ω) {a b : Ω} (hb : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero O.valuation).2 hb))]
theorem v815630 {a : Ω} (h : a ∈ O) : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 h
theorem w841299 {a : Ω} (h0 : a ≠ 0) (h : a ∈ O) (h' : a⁻¹ ∈ O) : O.valuation a = 1 := by
  have := (v759039 O (a := 1) h0).2 (by rwa [one_div])
  rw [_root_.map_one] at this
  exact le_antisymm (v815630 h) this
theorem w623822 {a : Ω} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O :=
  ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
theorem w042375 (φ : Ω →+* Ω') (O : ValuationSubring Ω') (a b : Ω) :
    (O.comap φ).valuation a ≤ (O.comap φ).valuation b ↔ O.valuation (φ a) ≤ O.valuation (φ b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [v759039 _ hb, v759039 _ ((_root_.map_ne_zero φ).2 hb), ← map_div₀]
    rfl
theorem v930350 (φ : Ω →+* Ω') (O : ValuationSubring Ω') (a b : Ω) :
    (O.comap φ).valuation a = (O.comap φ).valuation b ↔ O.valuation (φ a) = O.valuation (φ b) := by
  rw [le_antisymm_iff, le_antisymm_iff, w042375, w042375]
theorem w814341 (φ : Ω →+* Ω') (O : ValuationSubring Ω') (a : Ω) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have := v930350 φ O a 1
  rwa [_root_.map_one, _root_.map_one, _root_.map_one] at this
theorem w559312 (φ : Ω →+* Ω') (O : ValuationSubring Ω') (a : Ω) :
    (O.comap φ).valuation a < 1 ↔ O.valuation (φ a) < 1 := by
  have := w042375 φ O 1 a
  rw [_root_.map_one, _root_.map_one, _root_.map_one] at this
  rw [← not_le, ← not_le, this]
theorem w528475 [Algebra k Ω] (hO : Over k O) {c : k} (h : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 :=
  w841299 ((_root_.map_ne_zero _).2 h) (hO c) (by rw [← map_inv₀]; exact hO _)

theorem w102276 (p : Polynomial Ω) : p ∈ Polynomial.lifts (algebraMap O Ω) ↔ ∀ n, p.coeff n ∈ O := by
  rw [lifts_iff_coeff_lifts]
  exact forall_congr' fun n => ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
theorem w148432 (T : Finset Ω) (hT : ∀ a ∈ T, a ∈ O) (hd : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a - b)⁻¹ ∈ O) (P : Polynomial Ω)
    (hP : P.degree < T.card) (h : ∀ a ∈ T, P.eval a ∈ O) : ∀ n, P.coeff n ∈ O := by
  classical
  have hC : ∀ a ∈ O, C a ∈ Polynomial.lifts (algebraMap O Ω) := fun a ha => C'_mem_lifts ⟨⟨a, ha⟩, rfl⟩
  have e : P = ∑ i ∈ T, C (P.eval i) * ∏ j ∈ T.erase i, C (i - j)⁻¹ * (X - C j) :=
    Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hP
  rw [← w102276, e]
  refine sum_mem fun i hi => mul_mem (hC _ (h i hi)) (prod_mem fun j hj => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
  rw [sub_eq_add_neg X, ← C_neg]
  exact mul_mem (hC _ (hd i hi j h2 h1.symm)) (add_mem (X_mem_lifts _) (hC _ (neg_mem (hT j h2))))
theorem w414807 {χ : Polynomial Ω} (hm : χ.Monic) (hχ : ∀ n, χ.coeff n ∈ O) {θ : Ω} (h : χ.eval θ = 0) : θ ∈ O := by
  obtain ⟨p, rfl, -, hp⟩ := lifts_and_degree_eq_and_monic ((w102276 χ).2 hχ) hm
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω) (x := θ)).1 ⟨p, hp, by rwa [eval_map] at h⟩
  exact hz ▸ z.2
theorem w784498 {χ a b : Polynomial Ω} (hab : a * χ + b * derivative χ = 1) (hχ : ∀ n, χ.coeff n ∈ O) (hb : ∀ n, b.coeff n ∈ O)
    {θ θ' : Ω} (h1 : θ ∈ O) (h2 : θ' ∈ O) (h : χ.eval θ = 0) (h' : χ.eval θ' = 0) (w713276 : θ ≠ θ') : (θ - θ')⁻¹ ∈ O := by
  obtain ⟨p, rfl⟩ := (mem_lifts _).1 ((w102276 χ).2 hχ)
  obtain ⟨q, rfl⟩ := (mem_lifts _).1 ((w102276 b).2 hb)
  have he : ∀ (p : O[X]) (x : O), algebraMap O Ω (p.eval x) = (p.map (algebraMap O Ω)).eval (x : Ω) := fun p x => by
    rw [eval_map]
    exact (eval₂_at_apply _ x).symm
  obtain ⟨z, hz⟩ := binomExpansion p ⟨θ', h2⟩ (⟨θ, h1⟩ - ⟨θ', h2⟩)
  have h3 := congrArg (algebraMap O Ω) hz
  rw [add_sub_cancel, _root_.map_add, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow, he, he, he,
    ← derivative_map] at h3
  have h4 := congrArg (eval θ') hab
  rw [eval_add, eval_mul, eval_mul, h', eval_one, ← he q ⟨θ', h2⟩] at h4
  have h5 : (p.map (algebraMap O Ω)).eval θ = (p.map (algebraMap O Ω)).eval θ' +
      (derivative (p.map (algebraMap O Ω))).eval θ' * (θ - θ') + (z : Ω) * (θ - θ') ^ 2 := h3
  rw [h, h'] at h5
  have w911673 : (derivative (p.map (algebraMap O Ω))).eval θ' = -(z : Ω) * (θ - θ') :=
    mul_right_cancel₀ (sub_ne_zero.2 w713276) (by linear_combination -h5)
  rw [inv_eq_of_mul_eq_one_right (b := algebraMap O Ω (q.eval ⟨θ', h2⟩) * -(z : Ω)) (by rw [← h4, w911673]; ring)]
  exact mul_mem (q.eval (⟨θ', h2⟩ : O)).2 (neg_mem z.2)
theorem v207764 [Infinite k] [Algebra k Ω] (hO : Over k O) (T : Set Ω) (hT : T.Finite) :
    ∃ c : k, ∀ u ∈ T, 1 ≤ O.valuation (u - algebraMap k Ω c) := by
  obtain ⟨c, hc⟩ := (hT.biUnion (t := fun u => {c : k | O.valuation (u - algebraMap k Ω c) < 1}) fun u _ =>
    Set.Subsingleton.finite fun c hc c' hc' => by
      by_contra w713276
      have := O.valuation.map_sub_lt hc' hc
      rw [sub_sub_sub_cancel_left, ← _root_.map_sub, w528475 hO (sub_ne_zero.2 w713276)] at this
      exact lt_irrefl _ this).exists_notMem
  exact ⟨c, fun u hu => not_lt.1 fun h => hc (Set.mem_biUnion hu h)⟩

variable [Algebra F Ω]
theorem v422919 (O : ValuationSubring Ω) {x : Ω} (h0 : x ≠ 0) (h : IsAlgebraic F x) :
    ∃ (N : ℕ) (b : F), N ≠ 0 ∧ b ≠ 0 ∧ O.valuation x ^ N = O.valuation (algebraMap F Ω b) := by
  obtain ⟨p, hp, h⟩ := h
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at h
  have hc : ∀ i ∈ p.support, O.valuation (algebraMap F Ω (p.coeff i)) ≠ 0 := fun i hi => by
    simpa using mem_support_iff.1 hi
  have hx : ∀ i : ℕ, O.valuation x ^ i ≠ 0 := fun i => pow_ne_zero _ (by simpa using h0)
  have key : ∀ i ∈ p.support, ∀ j ∈ p.support, i < j → O.valuation (algebraMap F Ω (p.coeff i) * x ^ i) =
      O.valuation (algebraMap F Ω (p.coeff j) * x ^ j) →
      ∃ (N : ℕ) (b : F), N ≠ 0 ∧ b ≠ 0 ∧ O.valuation x ^ N = O.valuation (algebraMap F Ω b) := fun i hi j hj hij e => by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hij.le
    refine ⟨N, p.coeff i / p.coeff (N + i), by omega, div_ne_zero (mem_support_iff.1 hi) (mem_support_iff.1 hj), ?_⟩
    rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow, pow_add, ← mul_assoc] at e
    rw [map_div₀, map_div₀, eq_div_iff (hc _ hj), mul_right_cancel₀ (hx i) e, mul_comm]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => O.valuation (algebraMap F Ω (p.coeff i) * x ^ i))
    (support_nonempty.2 hp)
  by_contra hn
  have := O.valuation.map_sum_eq_of_lt (f := fun i => algebraMap F Ω (p.coeff i) * x ^ i) hj fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    refine lt_of_le_of_ne (hmax i h1) fun e => hn ?_
    rcases lt_or_gt_of_ne (Finset.notMem_singleton.1 h2) with h3 | h3
    exacts [key i h1 j hj h3 e, key j hj i h1 h3 e.symm]
  rw [h, _root_.map_zero, _root_.map_mul, _root_.map_pow] at this
  exact mul_ne_zero (hc j hj) (hx j) this.symm
theorem w217993 (q : ℕ) [ExpChar F q] {z : Ω} (h : IsAlgebraic F z) : ∃ e, IsSeparable F (z ^ q ^ e) := by
  obtain ⟨g, hg, e, he⟩ := (minpoly.irreducible h.isIntegral).hasSeparableContraction q
  exact ⟨e, hg.of_dvd (minpoly.dvd F _ (by rw [← expand_aeval, he, minpoly.aeval]))⟩

variable [Infinite k] [Algebra k Ω]
theorem w154500 [IsAlgClosed Ω] (hO : Over k O) (hk : ∀ c : k, ∃ c' : F, algebraMap F Ω c' = algebraMap k Ω c) {χ a b : F[X]}
    (hm : χ.Monic) (hab : a * χ + b * derivative χ = 1) (hχ : ∀ n, algebraMap F Ω (χ.coeff n) ∈ O)
    (hb : ∀ n, algebraMap F Ω (b.coeff n) ∈ O) {θ : Ω} (h0 : aeval θ χ = 0) (g : F[X]) :
    ∃ c : F, O.valuation (aeval θ g) = O.valuation (algebraMap F Ω c) := by
  classical
  by_cases hx : aeval θ g = 0
  · exact ⟨0, by rw [hx, _root_.map_zero (algebraMap F Ω)]⟩
  have hi : IsIntegral F θ := ⟨χ, hm, by rwa [← aeval_def]⟩
  have w672845 := minpoly.dvd F θ h0
  obtain ⟨T, hT, hcard⟩ : ∃ T : Finset Ω, (∀ z ∈ T, aeval z (minpoly F θ) = 0) ∧ T.card = (minpoly F θ).natDegree :=
    ⟨((minpoly F θ).rootSet Ω).toFinset, fun z hz => aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.1 hz), by
      rw [Set.toFinset_card, card_rootSet_eq_natDegree (Separable.of_dvd ⟨a, b, hab⟩ w672845) (IsAlgClosed.splits _)]⟩
  have hr : ∀ z : Ω, aeval z (minpoly F θ) = 0 → (χ.map (algebraMap F Ω)).eval z = 0 := fun z hz => by
    rw [eval_map_algebraMap]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero w672845 hz
  have hχ' : ∀ n, (χ.map (algebraMap F Ω)).coeff n ∈ O := fun n => by rw [coeff_map]; exact hχ n
  have w494166 : ∀ z : Ω, aeval z (minpoly F θ) = 0 → z ∈ O := fun z hz => w414807 (hm.map _) hχ' (hr z hz)
  obtain ⟨N, β, hN, hβ, w573381⟩ := v422919 (F := F) O hx
    (IsIntegral.of_mem_of_fg _ hi.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton F θ)).isAlgebraic
  obtain ⟨c, hc⟩ := v207764 hO _ ((T.finite_toSet.insert θ).image fun z => aeval z g ^ N / algebraMap F Ω β)
  obtain ⟨c', hc'⟩ := hk c
  obtain ⟨h, hh⟩ : ∃ h : F[X], ∀ z : Ω, aeval z h = aeval z g ^ N / algebraMap F Ω β - algebraMap k Ω c :=
    ⟨g ^ N * C β⁻¹ - C c', fun z => by
      rw [_root_.map_sub, _root_.map_mul, _root_.map_pow, aeval_C, aeval_C, hc', map_inv₀, div_eq_mul_inv]⟩
  have h1 : ∀ z ∈ insert θ (T : Set Ω), 1 ≤ O.valuation (aeval z h) := fun z hz => hh z ▸ hc _ ⟨z, hz, rfl⟩
  have hu : ∀ z : Ω, O.valuation (aeval z g ^ N / algebraMap F Ω β) = O.valuation (aeval z g / aeval θ g) ^ N := fun z => by
    rw [map_div₀, map_div₀, _root_.map_pow, ← w573381, div_pow]
  have h2 : O.valuation (aeval θ h) = 1 := by
    refine le_antisymm ?_ (h1 θ (Or.inl rfl))
    rw [hh]
    exact O.valuation.map_sub_le (by rw [hu, div_self hx, _root_.map_one, one_pow]) (v815630 (hO c))
  obtain ⟨p, q, hpq⟩ := (minpoly.irreducible hi).coprime_iff_not_dvd.2 fun hd : minpoly F θ ∣ h => by
    rw [aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval F θ), _root_.map_zero] at h2
    exact zero_ne_one h2
  obtain ⟨G, w417284, w688451⟩ : ∃ G : F[X], G.degree < (minpoly F θ).degree ∧
      ∀ z : Ω, aeval z (minpoly F θ) = 0 → aeval z G * aeval z h = aeval z g :=
    ⟨(g * q) %ₘ minpoly F θ, degree_modByMonic_lt _ (minpoly.monic hi), fun z hz => by
      have := congrArg (aeval z) hpq
      rw [_root_.map_add, _root_.map_mul, _root_.map_mul, hz, mul_zero, zero_add, _root_.map_one] at this
      rw [aeval_modByMonic_eq_self_of_root hz, _root_.map_mul, mul_assoc, this, mul_one]⟩
  have h3 := w148432 (O := O) T (fun z hz => w494166 z (hT z hz)) (fun z hz w hw => w784498 (a := a.map (algebraMap F Ω))
    (b := b.map (algebraMap F Ω)) (by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one]) hχ'
    (fun n => by rw [coeff_map]; exact hb n) (w494166 z (hT z hz)) (w494166 w (hT w hw)) (hr z (hT z hz)) (hr w (hT w hw)))
    (C (aeval θ g)⁻¹ * G.map (algebraMap F Ω)) (by
      rwa [degree_C_mul (inv_ne_zero hx), degree_map, hcard, ← degree_eq_natDegree (minpoly.ne_zero hi)]) fun z hz => by
      have e1 := h1 z (Or.inr hz)
      have e2 : O.valuation (aeval z g / aeval θ g) ≤ O.valuation (aeval z h) := by
        rcases le_or_gt (O.valuation (aeval z g / aeval θ g)) 1 with e | e
        · exact e.trans e1
        · have w694113 := (le_self_pow e.le hN).trans (hu z).ge
          rw [hh, O.valuation.map_sub_eq_of_lt_left ((v815630 (hO c)).trans_lt (e.trans_le w694113))]
          exact w694113
      have w033666 : aeval z h ≠ 0 := fun e => by simp [e] at e1
      rw [v759039 O w033666, ← w688451 z (hT z hz), div_right_comm, mul_div_cancel_right₀ _ w033666] at e2
      rwa [eval_mul, eval_C, eval_map_algebraMap, ← div_eq_inv_mul]
  by_contra w713276
  have h4 : O.valuation (aeval θ G) < O.valuation (aeval θ g) := by
    rw [aeval_eq_sum_range θ (p := G)]
    refine O.valuation.map_sum_lt (by simpa using hx) fun i _ => ?_
    have := h3 i
    rw [coeff_C_mul, coeff_map, ← div_eq_inv_mul, ← v759039 O hx] at this
    rw [Algebra.smul_def, _root_.map_mul]
    exact (mul_le_of_le_one_right' (v815630 (pow_mem (w494166 θ (minpoly.aeval F θ)) i))).trans_lt
      (lt_of_le_of_ne this fun e => w713276 ⟨_, e.symm⟩)
  rw [← w688451 θ (minpoly.aeval F θ), _root_.map_mul, h2, mul_one] at h4
  exact lt_irrefl _ h4
theorem w420304 (hO : Over k O) (hk : ∀ c : k, ∃ c' : F, algebraMap F Ω c' = algebraMap k Ω c) {χ a b : F[X]}
    (hm : χ.Monic) (hab : a * χ + b * derivative χ = 1) (hχ : ∀ n, algebraMap F Ω (χ.coeff n) ∈ O)
    (hb : ∀ n, algebraMap F Ω (b.coeff n) ∈ O) {θ : Ω} (h0 : aeval θ χ = 0) {x : Ω} (hx : x ∈ adjoin F {θ}) :
    ∃ c : F, O.valuation x = O.valuation (algebraMap F Ω c) := by
  obtain ⟨O', rfl, -⟩ := w776436 (L := AlgebraicClosure Ω) O (fun e : Empty => e.elim) algebraicIndependent_empty_type
  have hF := IsScalarTower.algebraMap_apply F Ω (AlgebraicClosure Ω)
  have hK := IsScalarTower.algebraMap_apply k Ω (AlgebraicClosure Ω)
  have key : ∀ g : F[X], ∃ c : F, (O'.comap (algebraMap Ω _)).valuation (aeval θ g) =
      (O'.comap (algebraMap Ω _)).valuation (algebraMap F Ω c) := fun g => by
    obtain ⟨c, hc⟩ := w154500 (k := k) (O := O') (θ := algebraMap Ω _ θ) (fun c => by rw [hK]; exact hO c)
      (fun c => (hk c).imp fun c' e => by rw [hF, hK, e]) hm hab (fun n => by rw [hF]; exact hχ n)
      (fun n => by rw [hF]; exact hb n) (by rw [aeval_algebraMap_apply, h0, _root_.map_zero]) g
    exact ⟨c, (v930350 _ _ _ _).2 (by rwa [aeval_algebraMap_apply, hF] at hc)⟩
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F x).1 hx
  obtain ⟨c, hc⟩ := key r
  obtain ⟨c', hc'⟩ := key s
  exact ⟨c / c', by rw [map_div₀, map_div₀, map_div₀, hc, hc']⟩
theorem w248128 (hk : ∀ c : k, ∃ c' : F, algebraMap F Ω c' = algebraMap k Ω c) (T : Set Ω) (hT : T.Finite)
    (hs : ∀ θ ∈ T, IsSeparable F θ) : ∃ W : Set F, W.Finite ∧ ∀ O : ValuationSubring Ω, Over k O →
      (∀ w ∈ W, algebraMap F Ω w ∈ O) → (∀ θ ∈ T, θ ∈ O) ∧
        ∀ x ∈ adjoin F T, ∃ c : F, O.valuation x = O.valuation (algebraMap F Ω c) := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    refine ⟨∅, Set.finite_empty, fun O _ _ => ⟨fun _ h => h.elim, fun x hx => ?_⟩⟩
    rw [adjoin_empty, mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, rfl⟩
  | @insert θ T _ _ ih =>
    obtain ⟨W, h1, h2⟩ := ih fun z hz => hs z (Or.inr hz)
    obtain ⟨a, b, hab⟩ := hs θ (Or.inl rfl)
    have hm := minpoly.monic (hs θ (Or.inl rfl)).isIntegral
    refine ⟨W ∪ ((minpoly F θ).coeffs ∪ b.coeffs), h1.union ((Finset.finite_toSet _).union (Finset.finite_toSet _)),
      fun O hO hW => ?_⟩
    obtain ⟨h3, h4⟩ := h2 O hO fun w hw => hW w (Or.inl hw)
    have hc : ∀ p : F[X], (∀ w ∈ p.coeffs, algebraMap F Ω w ∈ O) → ∀ n, algebraMap F Ω (p.coeff n) ∈ O := fun p h n => by
      by_cases e : p.coeff n = 0
      · rw [e, _root_.map_zero]
        exact O.zero_mem
      · exact h _ (mem_coeffs_iff.2 ⟨n, mem_support_iff.2 e, rfl⟩)
    have hχ := hc _ fun w hw => hW w (Or.inr (Or.inl hw))
    have hb := hc _ fun w hw => hW w (Or.inr (Or.inr hw))
    refine ⟨fun z hz => hz.elim (fun e => ?_) (h3 z), fun x hx => ?_⟩
    · rw [e]
      exact w414807 (hm.map (algebraMap F Ω)) (fun n => by rw [coeff_map]; exact hχ n)
        (by rw [eval_map_algebraMap, minpoly.aeval])
    rw [Set.insert_eq, Set.union_comm, ← adjoin_adjoin_left] at hx
    obtain ⟨c, hc⟩ := w420304 (F := adjoin F T) (a := a.map (algebraMap F _)) (b := b.map (algebraMap F _)) hO
      (fun c => (hk c).elim fun c' e => ⟨algebraMap F _ c', e⟩) (hm.map (algebraMap F _)) (by
        rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one])
      (fun n => by rw [coeff_map]; exact hχ n) (fun n => by rw [coeff_map]; exact hb n)
      (by rw [aeval_map_algebraMap, minpoly.aeval]) hx
    exact (h4 c c.2).imp fun _ e => hc.trans e

end
end w955610.w801913
