import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w256676

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem v616128 {F K : Type} [Field F] [Field K] [Algebra F K] (hK : w199692 F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra w713276
    exact h p w713276 hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem v115335 {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (w418967 : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := w418967 (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem w957299 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : w652623 O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem w015933 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : w652623 O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end w256676

namespace w256676

theorem v233583 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : w652623 O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (w739831 : (B : Set K) ⊆ W) (w648258 : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (w498694 : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (w217322 : W.valuation s < 1) (w127074 : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, w900605, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp w900605
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with w839225
  have w515693 : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, w839225, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [w839225, MvPolynomial.notMem_support_iff.mp hm]
  have w335569 : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [w839225, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with w677583
  set U := S.filter (fun m => O.valuation (c m) = 1) with w119769
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (w515693 m)
  have w247376 : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm w032132
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact w032132 (Finset.mem_filter.mpr ⟨hm, h⟩)
  have w578485 : m₀ ∈ U := Finset.mem_filter.mpr ⟨w900605, by rw [w335569, map_one]⟩
  obtain ⟨m₁, w564130, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, w578485⟩
  set k := m₁ 0 with w082246
  set E := U.filter (fun m => m 0 = k) with w730890
  have w474193 : m₁ ∈ E := Finset.mem_filter.mpr ⟨w564130, rfl⟩
  obtain ⟨m₂, w170386, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, w474193⟩
  set e := m₂ 1 with w768611
  obtain ⟨w080088, w643058⟩ := Finset.mem_filter.mp w170386
  obtain ⟨w168592, hu1⟩ := Finset.mem_filter.mp w080088
  set u := c m₂ with w657862
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have w457044 : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (w739831 hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (w648258 hb)
  have w536415 : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, w515693 m⟩
  set w935852 := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with w628681
  have hsplit : s ^ k * w935852 =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, w628681, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have w188908 : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨w351207, w062960⟩ := Finset.mem_filter.mp hm
    have w032132 : m ∉ U := fun h => (not_le.mpr w062960) (hm₁ m h)
    have h1 := w498694 (c m) (w515693 m) (w247376 m w351207 w032132)
    rw [map_mul, map_mul, map_pow, w127074, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have w847812 : w935852 ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (w536415 m) (pow_mem hs _)) (pow_mem hb _)
  have w823039 : V.valuation w935852 < 1 := by
    have h : V.valuation (s ^ k * w935852) = V.valuation w935852 := by
      rw [map_mul, map_pow, w127074, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact w188908
  have w734758 := hVW w935852 w847812 w823039
  set S' := S.filter (fun m => ¬ m 0 < k) with w177208
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with w388461
  have w880312 := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have w291978 : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨w983123, w062960⟩ := Finset.mem_filter.mp hm
    have w342583 : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp w983123).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [w388461, map_mul, map_mul, map_pow, map_pow]
    have ha := w015933 hW (c m) (w515693 m)
    have w217862 : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le w217322 hpos
    have w539633 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact w217862
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation w935852 < 1 from w734758) w291978
    rwa [w628681, ← w880312, add_sub_cancel_right] at h
  set w465394 := S'.filter (fun m => m 0 = k) with w829579
  have w113036 := Finset.sum_filter_add_sum_filter_not w465394 (fun m => m 1 ≤ e) f
  have w085552 : W.valuation (∑ m ∈ w465394.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨w672888, w049095⟩ := Finset.mem_filter.mp hm
    obtain ⟨w983123, w062960⟩ := Finset.mem_filter.mp w672888
    have w351207 : m ∈ S := (Finset.mem_filter.mp w983123).1
    have w032132 : m ∉ U := fun h => w049095 (hm₂ m (Finset.mem_filter.mpr ⟨h, w062960⟩))
    have ha := w957299 hW (c m) (w247376 m w351207 w032132)
    rw [w388461, map_mul, map_mul, map_pow, map_pow]
    have w217862 : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le w217322.le
    have w539633 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have w677075 : W.valuation (∑ m ∈ w465394.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 w085552
    rwa [← w113036, add_sub_cancel_right] at h
  set w912665 := w465394.filter (fun m => m 1 ≤ e) with w396929
  have w368665 : m₂ ∈ w912665 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨w168592, ?_⟩, w643058⟩,
      le_rfl⟩
    omega
  have w994247 : ∀ m ∈ w912665, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let w752463 : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (w515693 m) w457044⟩
  have w416764 : w752463 m₂ = 1 := Subtype.ext (by simp [w752463, ← w657862, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ w912665, Polynomial.C (w752463 m) * Polynomial.X ^ (m 1) with w799495
  refine ⟨g, ?_, ?_⟩
  · rw [w799495, ← Finset.add_sum_erase w912665 _ w368665, w416764, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨w211676, w820445⟩ := Finset.mem_erase.mp hm
    obtain ⟨w062960, w049095⟩ := w994247 m w820445
    have w713276 : m 1 ≠ e := by
      intro h
      apply w211676
      ext i
      fin_cases i
      · simp [w062960, w643058]
      · simp [h, w768611]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne w049095 w713276)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ w912665, f m := by
      rw [w799495, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨w062960, -⟩ := w994247 m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, w388461]
      simp only [w062960, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ w912665, f m)
        ≤ 1 * W.valuation (∑ m ∈ w912665, f m) := by gcongr; exact w015933 hW _ w457044
      _ < 1 := by rw [one_mul]; exact w677075

end w256676

theorem w256676 : w878502 := by
  intro w840653 hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (w840653 F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.w348245
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with w340954
  have w485110 : (π : K) = algebraMap F K (ϖ : F) := rfl
  have w477261 : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have w062432 : (Ideal.span {π}).IsRadical := w477261 ▸ w256676.v115335 O B hB.red
  have w452736 : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← w485110, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have w717177 : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have w159613 := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.w348245 w452736 w062432 hq
    exact ⟨V, h1, h2, h4⟩
  choose! w376745 w708712 w786769 w084804 using hC
  refine ⟨w159613.toFinset.image w376745, ?_⟩
  intro W w970608 hW w739831 b hb
  have w713667 : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have w888696 : B.toSubring ≤ W.toSubring := fun x hx => w739831 hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion w888696) with w218842
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion w888696 x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (w256676.w957299 hW _ w717177)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have w576675 : q.IsPrime := hq.1.1
  have w847921 : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (w739831 x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply w970608
    have hle : w376745 q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (w708712 q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (w847921 t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact w847921 a
    have heq : w376745 q = W := by
      by_contra w713276
      exact w713667 ((w084804 q hq).2 W (lt_of_le_of_ne hle w713276))
    rw [Finset.mem_image]
    exact ⟨q, w159613.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, w217862, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := w256676.v616128 hK (s : K) b
    have w648258 : (B : Set K) ⊆ w376745 q := by
      intro x hx
      refine (w708712 q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp w576675.ne_top
    have hwB : ∀ x : B, (w376745 q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (w648258 x.2)
    have hVW : ∀ x ∈ B, (w376745 q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (w786769 q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have w250957 : (w376745 q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((w786769 q hq π).mpr h1)
    have w498694 : ∀ a : F, a ∈ O → O.valuation a < 1 → (w376745 q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (w376745 q).valuation (algebraMap O B c : K) * (w376745 q).valuation (π : K)
          ≤ 1 * (w376745 q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact w250957
    have w217322 : W.valuation (s : K) < 1 := (hp s).mp w217862
    have w127074 : (w376745 q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((w786769 q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact w256676.v233583 hW s.2 hb w739831 w648258 hVW w498694 w217322 w127074 P hP0 hP

end w439130.w893729.Scheme
