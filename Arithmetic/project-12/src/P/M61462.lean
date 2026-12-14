import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w559730

open Polynomial IntermediateField

theorem w885394 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {y : L}
    (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) : ∀ P : k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem w999443 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => w885394 v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ w586492
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => w586492 (Subtype.ext (by simp [e]))
  have w911673 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := w911673
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7 : v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have w376869 := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at w376869
  exact (mul_lt_one_of_lt_of_le h1 h7).ne w376869

theorem w850500 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : w030724 k L) :
    (v566686 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => w999443 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem w808991 : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

theorem w821604 {L : Type} [Field L] [Algebra ℂ L] (t x : L) (ht : ℂ⟮t⟯ = ⊤)
    (hx : Transcendental ℂ x) : Transcendental ℂ t := by
  intro h
  apply hx
  have : FiniteDimensional ℂ ℂ⟮t⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := ht ▸ IntermediateField.mem_top
  exact (IsAlgebraic.of_finite ℂ (⟨x, hxm⟩ : ℂ⟮t⟯)).algHom (IntermediateField.val _)

def w186689 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    show toLex ((0 : ℝ), a.toAdd + b.toAdd) = toLex ((0 : ℝ), a.toAdd) + toLex ((0 : ℝ), b.toAdd)
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem w631778 : Monotone w186689 := by
  intro a b h
  show toLex ((0 : ℝ), a.toAdd) ≤ toLex ((0 : ℝ), b.toAdd)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem w257305 (γ : WithZero (Multiplicative ℤ)) :
    w553964 (WithZero.map' w186689 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [w553964]
  · rw [← WithZero.coe_unzero h, WithZero.map'_coe, w553964, dif_neg WithZero.coe_ne_zero,
      WithZero.unzero_coe]
    rfl

theorem w436869 (n : ℤ) :
    w875373 (WithZero.map' w186689 (WithZero.exp n)) = -n := by
  show w875373 (WithZero.map' w186689 ((Multiplicative.ofAdd n : Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))) = -n
  rw [WithZero.map'_coe, w875373, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem w063348 (c : ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℂ[X]) (w573381 : v.asIdeal = Ideal.span {X - C c}) :
    v.intValuation Q = WithZero.exp (-(Q.rootMultiplicity c : ℤ)) := by
  have key : ∀ n : ℕ, n ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {Q})).factors ↔
      n ≤ Q.rootMultiplicity c := by
    intro n
    rw [le_rootMultiplicity_iff hQ, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← w573381,
      ← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg hQ, WithZero.exp_le_exp,
      neg_le_neg_iff, Nat.cast_le]
  rw [v.intValuation_if_neg hQ, Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)]

theorem w359368 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (c : ℂ) : ∃ v : Valuation L Γ, w877358 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → w875373 (v (aeval t Q)) = Q.rootMultiplicity c := by
  have w713276 : ∀ Q : ℂ[X], Q ≠ 0 → aeval t Q ≠ 0 := fun Q hQ h =>
    hQ (transcendental_iff.1 tt Q h)
  let e := RatFunc.liftAlgHom (aeval t : ℂ[X] →ₐ[ℂ] L)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (w713276 Q (nonZeroDivisors.ne_zero hQ)))
  have he : ∀ Q : ℂ[X], e (algebraMap ℂ[X] (RatFunc ℂ) Q) = aeval t Q := fun Q => by
    simpa using RatFunc.liftAlgHom_apply_div (aeval t : ℂ[X] →ₐ[ℂ] L)
      (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (w713276 Q (nonZeroDivisors.ne_zero hQ))) Q 1
  have hsurj : Function.Surjective e := fun x => by
    have h1 : ℂ⟮t⟯ ≤ e.fieldRange := IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨algebraMap ℂ[X] (RatFunc ℂ) X, by rw [he, aeval_X]⟩)
    rw [ht] at h1
    exact AlgHom.mem_fieldRange.1 (h1 IntermediateField.mem_top)
  let E : RatFunc ℂ ≃+* L := RingEquiv.ofBijective e ⟨e.toRingHom.injective, hsurj⟩
  let P : IsDedekindDomain.HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
      by simp [X_sub_C_ne_zero]⟩
  let w : Valuation L Γ := ((P.valuation (RatFunc ℂ)).map (WithZero.map' w186689)
    (WithZero.map'_mono w631778)).comap (E.symm : L →+* RatFunc ℂ)
  have hw : ∀ Q : ℂ[X], Q ≠ 0 → w875373 (w (aeval t Q)) = Q.rootMultiplicity c := by
    intro Q hQ
    have h1 : E.symm (aeval t Q) = algebraMap ℂ[X] (RatFunc ℂ) Q := E.symm_apply_eq.2 (he Q).symm
    show w875373 (WithZero.map' w186689 (P.valuation (RatFunc ℂ) (E.symm (aeval t Q)))) = _
    rw [h1, P.valuation_of_algebraMap, w063348 c Q hQ P rfl, w436869,
      neg_neg]
  refine ⟨w, ⟨fun g => w257305 _, fun a => ?_⟩, hw⟩
  rcases eq_or_ne a 0 with rfl | h
  · simp [w875373]
  · rw [← aeval_C t a, hw _ (C_ne_zero.2 h), rootMultiplicity_C, Nat.cast_zero]

theorem w869444 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem w405199 : w875373 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_one, ofLex_zero, Prod.snd_zero, neg_zero]

theorem w107772 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) : ∃ v : Valuation L Γ, w877358 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → w875373 (v (aeval t Q)) = -(Q.natDegree : ℤ) := by
  have t0 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  have hs : ℂ⟮t⁻¹⟯ = ⊤ := by
    refine top_le_iff.1 (ht ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have w684822 : Transcendental ℂ t⁻¹ := fun h => tt (IsAlgebraic.inv_iff.1 h)
  obtain ⟨v, w573381, hQ⟩ := w359368 t⁻¹ hs w684822 0
  refine ⟨v, w573381, fun Q w307765 => ?_⟩
  let _ : Invertible t := invertibleOfNonzero t0
  have e : aeval t Q = aeval t⁻¹ Q.reverse * t ^ Q.natDegree := by
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have w575353 : Q.reverse ≠ 0 := fun z => w307765 (reverse_eq_zero.1 z)
  have h1 : w875373 (v (aeval t⁻¹ Q.reverse)) = 0 := by
    rw [hQ _ w575353, Nat.cast_eq_zero]
    refine rootMultiplicity_eq_zero fun h => ?_
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
    exact w307765 (leadingCoeff_eq_zero.1 h)
  have h2 : w875373 (v t⁻¹) = 1 := by
    have w162929 : rootMultiplicity (0 : ℂ) X = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
    rw [← aeval_X (R := ℂ) t⁻¹, hQ X X_ne_zero, w162929, Nat.cast_one]
  have w326395 : v t ≠ 0 := (v.ne_zero_iff).2 t0
  have w339153 : v t⁻¹ ≠ 0 := (v.ne_zero_iff).2 (inv_ne_zero t0)
  have h3 : w875373 (v t) = -1 := by
    have := w869444 w326395 w339153
    rw [← map_mul, mul_inv_cancel₀ t0, map_one, h2] at this
    have w802905 := w405199
    omega
  have h4 : ∀ n : ℕ, w875373 (v (t ^ n)) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp [w405199]
    | succ n ih =>
      rw [pow_succ, map_mul, w869444 ((v.ne_zero_iff).2 (pow_ne_zero _ t0)) w326395, ih,
        h3]
      push_cast; ring
  have a0 : aeval t⁻¹ Q.reverse ≠ 0 := by
    intro z
    have := e
    rw [z, zero_mul] at this
    exact w307765 (by
      by_contra q0
      exact tt ⟨Q, q0, this⟩)
  rw [e, map_mul, w869444 ((v.ne_zero_iff).2 a0)
    ((v.ne_zero_iff).2 (pow_ne_zero _ t0)), h1, h4, zero_add]

theorem w663883 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) :
    ∃ (g : L) (P : Fin 4 → ℂ[X]), g ≠ 0 ∧ (∀ i, P i ≠ 0) ∧
      (∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) ∧ ∀ i, u i = g * aeval t (P i) := by
  have hmem : ∀ i, ∃ r s : ℂ[X], u i = aeval t r / aeval t s := fun i => by
    have h : u i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (u i)).1 h
  choose r s hrs using hmem
  have hs : ∀ i, aeval t (s i) ≠ 0 := fun i e => hu i (by rw [hrs i, e, div_zero])
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → ℂ[X], ∀ i, R i = r i * ∏ k ∈ Finset.univ.erase i, s k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, w308868⟩ : ∃ Q : ℂ[X], Q = ∏ k, s k := ⟨_, rfl⟩
  have hQ : aeval t Q ≠ 0 := by
    rw [w308868, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hs k
  have w020529 : ∀ i, u i = aeval t (R i) / aeval t Q := fun i => by
    have hp : aeval t Q = aeval t (s i) * ∏ k ∈ Finset.univ.erase i, aeval t (s k) := by
      rw [w308868, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have w713276 : ∏ k ∈ Finset.univ.erase i, aeval t (s k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hs k
    rw [hp, hrs i, hR i, map_mul, map_prod, mul_div_mul_right _ _ w713276]
  obtain ⟨S, hRS, hS1⟩ := Finset.extract_gcd R (Finset.univ_nonempty (α := Fin 4))
  have w221876 : R 0 ≠ 0 := fun e => hu 0 (by rw [w020529 0, e, map_zero, zero_div])
  have hG : Finset.univ.gcd R ≠ 0 := fun e => w221876 (by rw [hRS 0 (Finset.mem_univ _), e, zero_mul])
  have w112793 : aeval t (Finset.univ.gcd R) ≠ 0 := fun e => tt ⟨_, hG, e⟩
  have hu' : ∀ i, u i = aeval t (Finset.univ.gcd R) / aeval t Q * aeval t (S i) := fun i => by
    rw [w020529 i, hRS i (Finset.mem_univ _), map_mul, mul_div_right_comm]
  refine ⟨aeval t (Finset.univ.gcd R) / aeval t Q, S, div_ne_zero w112793 hQ, fun i e => hu i ?_,
    fun π hπ => ?_, hu'⟩
  · rw [hu' i, e, map_zero, mul_zero]
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hπ.not_isUnit (isUnit_of_dvd_one (hS1 ▸ Finset.dvd_gcd fun b _ => h b))

theorem w536000 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem w553352 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b) (h : a ≤ b) :
    w875373 b ≤ w875373 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · linarith

theorem w193300 {L : Type} [Field L] [Algebra ℂ L] (t : L) (u : Fin 4 → L) (g : L)
    (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (hP : ∀ i, aeval t (P i) ≠ 0)
    (w220496 : ∀ i, u i = g * aeval t (P i)) (v : Valuation L Γ) (w573381 : w877358 ℂ v) (m : Fin 4 → ℤ)
    (hm : ∀ i, w875373 (v (aeval t (P i))) = m i) :
    ∃ k, (∀ j, m k ≤ m j) ∧ ∀ i, v121985 v u i = m i - m k := by
  have w713276 : ∀ i, v (aeval t (P i)) ≠ 0 := fun i => v.ne_zero_iff.2 (hP i)
  have w806244 : v g ≠ 0 := v.ne_zero_iff.2 hg
  have hu : ∀ i, w875373 (v (u i)) = w875373 (v g) + m i := fun i => by
    rw [w220496, map_mul, w536000 w806244 (w713276 i), hm]
  have hu0 : ∀ i, v (u i) ≠ 0 := fun i => by rw [w220496, map_mul]; exact mul_ne_zero w806244 (w713276 i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => v (u i)
  have hA : n746359 v u = v (u k) := hk
  refine ⟨k, fun j => ?_, fun i => ?_⟩
  · have hle : v (u j) ≤ v (u k) := hk ▸ Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j)
    have := w553352 (hu0 j) (hu0 k) (by rw [w573381.1, w573381.1]) hle
    rw [hu, hu] at this; linarith
  · simp only [v121985, hA, hu]; ring

theorem w694856 {L : Type} [Field L] [Algebra ℂ L] (t : L) (tt : Transcendental ℂ t)
    (u : Fin 4 → L) (hsum : ∑ i, u i = 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (w592256 : ∃ i j, Transcendental ℂ (u i / u j)) (hat : w985607 ℂ u fun _ e => e = 0 ∨ 7 ≤ e)
    (g : L) (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (h0 : ∀ i, P i ≠ 0)
    (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) (w220496 : ∀ i, u i = g * aeval t (P i))
    (hA : ∀ c : ℂ, ∃ v : Valuation L Γ, w877358 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → w875373 (v (aeval t Q)) = Q.rootMultiplicity c)
    (hB : ∃ v : Valuation L Γ, w877358 ℂ v ∧ ∀ Q : ℂ[X], Q ≠ 0 → w875373 (v (aeval t Q)) = -(Q.natDegree : ℤ)) :
    ∑ i, P i = 0 ∧ (∀ i j, i ≠ j → P i + P j ≠ 0) ∧ (∃ i, 0 < (P i).natDegree) ∧
      (∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c) ∧
      ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
        (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree := by
  have hP : ∀ i, aeval t (P i) ≠ 0 := fun i e => tt ⟨P i, h0 i, e⟩
  have w846707 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hs
    refine tt ⟨_, hs, ?_⟩
    have : g * aeval t (∑ i, P i) = 0 := by
      rw [map_sum, Finset.mul_sum]; simp only [← w220496]; exact hsum
    exact (mul_eq_zero.1 this).resolve_left hg
  · intro i j hij hs
    apply hoff i j hij
    rw [w220496, w220496, ← mul_add, ← map_add, hs, map_zero, mul_zero]
  · by_contra hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := w592256
    have hc : ∀ k, P k = C ((P k).coeff 0) := fun k =>
      eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hn k))
    have hu' : ∀ k, u k = g * algebraMap ℂ L ((P k).coeff 0) := fun k => by
      rw [w220496 k, ← aeval_C t, ← hc k]
    apply hij
    rw [hu' i, hu' j, mul_div_mul_left _ _ hg, ← map_div₀]
    exact isAlgebraic_algebraMap _
  · intro i c
    obtain ⟨v, w573381, w734758⟩ := hA c
    obtain ⟨k, hk, ho⟩ := w193300 t u g P hg hP w220496 v w573381
      (fun i => ((P i).rootMultiplicity c : ℤ)) (fun i => w734758 _ (h0 i))
    obtain ⟨w450000, w532320⟩ := hcop _ (irreducible_X_sub_C c)
    have m0 : (P w450000).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero fun r => w532320 (dvd_iff_isRoot.2 r)
    have w058584 := hk w450000
    simp only [m0] at w058584
    have h1 : w875373 (v (aeval t (X - C c))) = 1 := by
      rw [w734758 _ (X_sub_C_ne_zero c), rootMultiplicity_X_sub_C_self]; rfl
    have := hat v w573381 ⟨_, h1⟩ i
    beta_reduce at this
    rw [ho] at this
    omega
  · intro i
    obtain ⟨v, w573381, w734758⟩ := hB
    obtain ⟨k, hk, ho⟩ := w193300 t u g P hg hP w220496 v w573381
      (fun i => -((P i).natDegree : ℤ)) (fun i => w734758 _ (h0 i))
    have hd : (P k).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
      refine le_antisymm (Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ k))
        (Finset.sup_le fun j _ => ?_)
      have := hk j
      omega
    have hx : v t ≠ 0 := v.ne_zero_iff.2 w846707
    have htv : w875373 (v t) = -1 := by
      have := w734758 X X_ne_zero
      rw [aeval_X, natDegree_X] at this
      exact this
    have w802905 : w875373 (1 : Γ) = 0 := by simp [w875373]; rfl
    have w038255 : w875373 (v t⁻¹) = 1 := by
      have e := w536000 hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx, w802905, htv] at e
      rw [map_inv₀]; omega
    have := hat v w573381 ⟨_, w038255⟩ i
    beta_reduce at this
    rw [ho] at this
    rw [← hd]
    omega

theorem w303201 (hD : w216952) (P : Fin 4 → ℂ[X]) (h0 : ∀ i, P i ≠ 0) (hs : ∑ i, P i = 0)
    (hoff : ∀ i j, i ≠ j → P i + P j ≠ 0) (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i)
    (hnc : ∃ i, 0 < (P i).natDegree)
    (hm : ∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c)
    (hd : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree) : False := by
  have hsup : ∀ i, (P i).natDegree ≤ Finset.univ.sup fun k => (P k).natDegree :=
    fun i => Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ i)
  have hpos : 0 < Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, hi⟩ := hnc
    exact lt_of_lt_of_le hi (hsup i)
  have hex : ∃ i, (P i).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (P k).natDegree
    exact ⟨i, hi.symm⟩
  have w795580 : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      ((P i).natDegree < (Finset.univ.sup fun k => (P k).natDegree) ∧
        (P i).natDegree + 7 ≤ (Finset.univ.sup fun k => (P k).natDegree) + 0) := by
    intro i
    rcases hd i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have w098827 : ∀ i π, Irreducible π → π ∣ P i → π ^ 7 ∣ P i * 1 := by
    intro i π hπ hdvd
    rw [mul_one]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root π (degree_pos_of_irreducible hπ).ne'
    have h1 : X - C c ∣ π := dvd_iff_isRoot.2 hc
    have h2 := (irreducible_X_sub_C c).associated_of_dvd hπ h1
    have h3 : IsRoot (P i) c := dvd_iff_isRoot.1 (h1.trans hdvd)
    have h4 : 0 < rootMultiplicity c (P i) := (rootMultiplicity_pos (h0 i)).2 h3
    have h5 : 7 ≤ rootMultiplicity c (P i) := (hm i c).resolve_left h4.ne'
    exact (h2.pow_pow (n := 7)).dvd_iff_dvd_left.1 ((le_rootMultiplicity_iff (h0 i)).1 h5)
  have := hD ℂ P 1 _ 0 hs h0 hoff hcop hpos hex w795580 one_ne_zero w098827
  rw [natDegree_one] at this
  omega

def w946974 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w422806 (n : ℤ) : w875373 (w946974 n) = -n := by
  simp [w875373, w946974]

theorem w430615 (n : ℤ) : w553964 (w946974 n) = 0 := by
  simp [w553964, w946974]

theorem w272000 (n : ℤ) : w946974 n ≠ 0 := WithZero.coe_ne_zero

theorem w302806 (a b : ℤ) :
    w946974 (a + b) = w946974 a * w946974 b := by
  simp only [w946974, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add, Prod.mk_add_mk,
    add_zero]

theorem w288097 (a b : ℤ) : w946974 a ≤ w946974 b ↔ a ≤ b := by
  simp [w946974, Prod.Lex.toLex_le_toLex]

theorem w072919 {γ : Γ} (h : γ ≠ 0) (hl : w553964 γ = 0) :
    γ = w946974 (-w875373 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ y : ℝ × ℤ, Multiplicative.ofAdd (toLex y) = x :=
    ⟨ofLex (Multiplicative.toAdd x), rfl⟩
  simp [w553964] at hl
  simp [w875373, w946974, hl]

theorem w211110 : w946974 0 = 1 := rfl

theorem w892189 : w875373 (1 : Γ) = 0 := by
  rw [← w211110, w422806, neg_zero]

theorem w276351 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : w553964 γ = 0) (w079641 : w553964 δ = 0) :
    γ ≤ δ ↔ w875373 δ ≤ w875373 γ := by
  rw [w072919 h1 l1, w072919 h2 w079641, w288097,
    w422806, w422806, neg_neg, neg_neg, neg_le_neg_iff]

theorem w117885 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : w553964 γ = 0) (w079641 : w553964 δ = 0) :
    w875373 (γ * δ) = w875373 γ + w875373 δ := by
  rw [w072919 h1 l1, w072919 h2 w079641, ← w302806,
    w422806, w422806, w422806]
  ring

def w158360 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, w553964 (w g) = 0) (w672845 : ∀ g, g ≠ 0 → (N : ℤ) ∣ w875373 (w g)) : Valuation L Γ where
  toFun g := if g = 0 then 0 else w946974 (-(w875373 (w g) / N))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte, map_one, w892189, Int.zero_ediv, neg_zero,
      w211110]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    rw [map_mul,
      w117885 ((w.ne_zero_iff).2 ha) ((w.ne_zero_iff).2 hb) (hlg a) (hlg b),
      Int.add_ediv_of_dvd_left (w672845 a ha), neg_add, w302806]
  map_add_le_max' a b := by
    by_cases hab : a + b = 0
    · simp [hab]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, hab, ↓reduceIte, le_max_iff, w288097, neg_le_neg_iff]
    have hN' : (0 : ℤ) ≤ N := by positivity
    have e := w.map_add a b
    rw [le_max_iff,
      w276351 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 ha) (hlg _) (hlg _),
      w276351 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 hb) (hlg _) (hlg _)] at e
    rcases e with e | e
    · exact Or.inl (Int.ediv_le_ediv (by omega) e)
    · exact Or.inr (Int.ediv_le_ediv (by omega) e)

theorem w569327 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, w553964 (w g) = 0) (w672845 : ∀ g, g ≠ 0 → (N : ℤ) ∣ w875373 (w g)) {g : L} (hg : g ≠ 0) :
    w158360 w N hN hlg w672845 g = w946974 (-(w875373 (w g) / N)) := by
  show (if g = 0 then _ else _) = _
  simp only [hg, ↓reduceIte]

theorem w097266 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, w553964 (w g) = 0) (w672845 : ∀ g, g ≠ 0 → (N : ℤ) ∣ w875373 (w g)) (g : L) :
    w875373 (w158360 w N hN hlg w672845 g) = w875373 (w g) / N := by
  by_cases hg : g = 0
  · subst hg
    have : (w158360 w N hN hlg w672845) 0 = 0 := map_zero _
    rw [this, map_zero]; simp [w875373]
  rw [w569327 w N hN hlg w672845 hg, w422806, neg_neg]

theorem w905603 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, w553964 (w g) = 0) (w672845 : ∀ g, g ≠ 0 → (N : ℤ) ∣ w875373 (w g)) (g : L) :
    w553964 (w158360 w N hN hlg w672845 g) = 0 := by
  by_cases hg : g = 0
  · subst hg
    have : (w158360 w N hN hlg w672845) 0 = 0 := map_zero _
    rw [this]; simp [w553964]
  rw [w569327 w N hN hlg w672845 hg, w430615]

theorem w265604 {L : Type} [Field L] (w : Valuation L Γ) (u : Fin 4 → L) :
    ∃ k, n746359 w u = w (u k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  exact ⟨k, hk⟩


theorem w252303 {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (j : L →+* F) (e : ℂ →+* K) (hj : ∀ c, j (algebraMap ℂ L c) = algebraMap K F (e c))
    (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) (hat : w985607 ℂ u fun _ e => e = 0 ∨ 7 ≤ e) :
    w985607 K (fun i => j (u i)) fun _ e => e = 0 ∨ 7 ≤ e := by
  intro v w573381 _ i
  set w : Valuation L Γ := v.comap j with w381514
  have hwa : ∀ g, w g = v (j g) := fun g => rfl
  have w472461 : v121985 v (fun i => j (u i)) i = v121985 w u i := rfl
  rw [w472461]
  have hlg : ∀ g, w553964 (w g) = 0 := fun g => w573381.1 (j g)
  have hw0 : ∀ g, g ≠ 0 → w g ≠ 0 := fun g hg => (w.ne_zero_iff).2 hg
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → w875373 (w (a * b)) = w875373 (w a) + w875373 (w b) := fun a b ha hb => by
    rw [map_mul, w117885 (hw0 a ha) (hw0 b hb) (hlg a) (hlg b)]
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ g, g ≠ 0 ∧ w875373 (w g) = n}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, w892189]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_ne_zero ha hb, hmul a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        have := hmul a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha, map_one, w892189] at this
        omega }
  obtain ⟨a, hH⟩ := Int.subgroup_cyclic H
  have mem : ∀ n, n ∈ H ↔ a ∣ n := fun n => by
    rw [hH, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have hdvd : ∀ g, g ≠ 0 → a ∣ w875373 (w g) := fun g hg => (mem _).1 ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := w265604 w u
  have w955860 : ∀ (w' : Valuation L Γ), v121985 w' u i = w875373 (w' (u i)) - w875373 (n746359 w' u) := fun _ => rfl
  by_cases a0 : a = 0
  · subst a0
    left
    rw [w955860, hk, zero_dvd_iff.1 (hdvd _ (hu i)), zero_dvd_iff.1 (hdvd _ (hu k)), sub_zero]
  set N : ℕ := a.natAbs with w902749
  have hN : 0 < N := Int.natAbs_pos.2 a0
  have w672845 : ∀ g, g ≠ 0 → (N : ℤ) ∣ w875373 (w g) := fun g hg => Int.natAbs_dvd.2 (hdvd g hg)
  obtain ⟨t, w846707, w187204⟩ : (N : ℤ) ∈ H := (mem _).2 (Int.dvd_natAbs.2 dvd_rfl)
  set w' := w158360 w N hN hlg w672845 with w773162
  have w088828 : ∀ g, w875373 (w' g) = w875373 (w g) / N := w097266 w N hN hlg w672845
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have w618899 : w877358 ℂ w' := by
    refine ⟨w905603 w N hN hlg w672845, fun c => ?_⟩
    rw [w088828, hwa, hj, w573381.2, Int.zero_ediv]
  have h1 : ∃ t, w875373 (w' t) = 1 := ⟨t, by rw [w088828, w187204, Int.ediv_self hN']⟩
  have hk' : n746359 w' u = w' (u k) := by
    refine le_antisymm (Finset.sup_le fun m _ => ?_)
      (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
    have hm : w (u m) ≤ w (u k) := hk ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m)
    rw [w276351 (hw0 _ (hu m)) (hw0 _ (hu k)) (hlg _) (hlg _)] at hm
    have hm' : w875373 (w (u k)) / N ≤ w875373 (w (u m)) / N := Int.ediv_le_ediv (by omega) hm
    rw [w569327 w N hN hlg w672845 (hu m),
      w569327 w N hN hlg w672845 (hu k),
      w288097]
    omega
  have key : v121985 w u i = N * v121985 w' u i := by
    rw [w955860, w955860, hk, hk', w088828, w088828, mul_sub, Int.mul_ediv_cancel' (w672845 _ (hu i)),
      Int.mul_ediv_cancel' (w672845 _ (hu k))]
  rw [key]
  rcases hat w' w618899 h1 i with h | h
  · left; rw [h, mul_zero]
  · right
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith

theorem w310726 {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (hC : w030724 ℂ L) (j : L →+* F)
    (w557215 : ∀ O ∈ v566686 ℂ L, ∃ v : Valuation F Γ, w877358 K v ∧ ∀ g, v (j g) ≤ 1 ↔ g ∈ O) :
    ∃ v : Valuation F Γ, w877358 K v ∧ ∃ g, 1 < v g := by
  obtain ⟨O, hO⟩ := w850500 hC
  obtain ⟨v, w573381, w772319⟩ := w557215 O hO
  obtain ⟨⟨t, ht, -⟩, -⟩ := hC
  have key : ∃ g, g ∉ O := by
    by_cases h : t ∈ O
    · obtain ⟨c, hc⟩ := hO.2 t h
      have h0 : t - algebraMap ℂ L c ≠ 0 := fun e =>
        ht (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
      refine ⟨(t - algebraMap ℂ L c)⁻¹, fun hm => ?_⟩
      have h1 := (O.valuation_le_one_iff _).2 hm
      have h2 : O.valuation (t - algebraMap ℂ L c) ≠ 0 := O.valuation.ne_zero_iff.2 h0
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 h2)] at h1
      exact (not_le.2 hc) h1
    · exact ⟨t, h⟩
  obtain ⟨g, hg⟩ := key
  exact ⟨v, w573381, j g, lt_of_not_ge fun h => hg ((w772319 g).1 h)⟩

theorem w286327 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w875373
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = _
  ring

theorem w155166 {a : Γ} (h1 : 1 < a) (hl : w553964 a = 0) : w875373 a ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := (zero_lt_one.trans h1).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  unfold w875373 at h0
  unfold w553964 at hl
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 hl
  have hx : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by simpa using h0)
  rw [hx, WithZero.coe_one] at h1
  exact lt_irrefl _ h1

theorem w500452 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : v121985 w (fun k => u k / u 0) i = v121985 w u i := by
  have hc : w (u 0)⁻¹ ≠ 0 := (map_ne_zero w).2 (inv_ne_zero (hu 0))
  have hn : n746359 w u ≠ 0 := ((zero_lt_iff.2 ((map_ne_zero w).2 (hu 0))).trans_le
    (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0))).ne'
  have e1 : n746359 w (fun k => u k / u 0) = n746359 w u * w (u 0)⁻¹ := by
    unfold n746359
    simp only [div_eq_mul_inv, map_mul]
    exact (Finset.apply_sup_eq_sup_comp (· * w (u 0)⁻¹)
      (fun x y => Monotone.map_sup (f := (· * w (u 0)⁻¹)) (fun _ _ h => by dsimp only; gcongr) x y)
      (by simp)).symm
  unfold v121985
  rw [e1]
  simp only [div_eq_mul_inv, map_mul]
  rw [w286327 ((map_ne_zero w).2 (hu i)) hc, w286327 hn hc]
  ring

theorem w298146 (w553929 : v748001) {K F : Type} [Field K] [Field F] [Algebra K F] (φ : ℂ ≃+* K)
    (D : Derivation K F F) (hF : w030724 K F) (hD : v078632 D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (w376869 : w985607 K u fun _ e => e = 0 ∨ e = 8) (v : Valuation F Γ) (w573381 : w877358 K v)
    (hv1 : ∃ g, 1 < v g) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (j' : F →+* L') (a : Fin 4 → L'),
      w030724 ℂ L' ∧ w236986 ℂ L' ≤ 1 ∧ (∀ i, a i ^ 8 = j' (u i / u 0)) ∧
      ∀ c : ℂ, j' (algebraMap K F (φ c)) = algebraMap ℂ L' c := by
  let _ : Algebra ℂ F := ((algebraMap K F).comp φ.toRingHom).toAlgebra
  have hA : ∀ c : ℂ, algebraMap ℂ F c = algebraMap K F (φ c) := fun _ => rfl
  have hA' : ∀ k : K, algebraMap K F k = algebraMap ℂ F (φ.symm k) := fun k => by
    rw [hA, φ.apply_symm_apply]
  have hP : ∀ w : Valuation F Γ, w877358 K w → w877358 ℂ w := fun w h =>
    ⟨h.1, fun c => by rw [hA]; exact h.2 _⟩
  have hP' : ∀ w : Valuation F Γ, w877358 ℂ w → w877358 K w := fun w h =>
    ⟨h.1, fun c => by rw [hA']; exact h.2 _⟩
  let D' : Derivation ℂ F F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Algebra.smul_def, hA]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun a b => D.leibniz a b }
  have hAlg : ∀ x : F, IsAlgebraic ℂ x → IsAlgebraic K x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).2 hp, by
      rw [aeval_def, eval₂_map]; exact e⟩
  have w037605 : ∀ x : F, IsAlgebraic K x → IsAlgebraic ℂ x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.symm.injective).2 hp, by
      have h : (algebraMap ℂ F).comp φ.symm.toRingHom = algebraMap K F :=
        RingHom.ext fun k => (hA' k).symm
      rw [aeval_def, eval₂_map, h]; exact e⟩
  have hC : w030724 ℂ F := by
    obtain ⟨⟨t, ht, hfin⟩, halg⟩ := hF
    refine ⟨⟨t, fun h => ht (hAlg t h), ?_⟩, fun x hx => ?_⟩
    · have hsub : ∀ x ∈ K⟮t⟯, x ∈ ℂ⟮t⟯ := by
        intro x hx
        have hle : K⟮t⟯.toSubfield ≤ ℂ⟮t⟯.toSubfield := by
          rw [adjoin_toSubfield]
          refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
          · rintro _ ⟨k, rfl⟩
            rw [hA']
            exact ℂ⟮t⟯.algebraMap_mem _
          · rw [Set.singleton_subset_iff]
            exact mem_adjoin_simple_self ℂ t
        exact hle hx
      let _ : Algebra K⟮t⟯ ℂ⟮t⟯ := RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have : IsScalarTower K⟮t⟯ ℂ⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Module.Finite.of_restrictScalars_finite K⟮t⟯ ℂ⟮t⟯ F
    · obtain ⟨c, hc⟩ := halg x (hAlg x hx)
      exact ⟨φ.symm c, (hA' c).symm.trans hc⟩
  have w948087 : v078632 D' :=
    ⟨fun g h => by
      obtain ⟨c, hc⟩ := hD.ker g h
      exact ⟨φ.symm c, hc.trans (hA' c)⟩,
     fun w hw g hg => hD.reg w (hP' w hw) g hg,
     fun g h => by
      obtain ⟨c, hc⟩ := hD.const g fun w hw => h w (hP w hw)
      exact ⟨φ.symm c, hc.trans (hA' c)⟩⟩
  have hu' : ∀ i, u i / u 0 ≠ 0 := fun i => div_ne_zero (hu i) (hu 0)
  have hat : w985607 ℂ (fun i => u i / u 0) fun _ e => 8 ∣ e := fun w hw ht i => by
    rw [w500452 w u hu i]
    rcases w376869 w (hP' w hw) ht i with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := hv1
  obtain ⟨L, _, _, j, a, hL, w977443, ha, -⟩ := w553929 ℂ F D' (fun i => u i / u 0) v hC w948087 hu'
    (div_self (hu 0)) hat (hP v w573381) ⟨g, w155166 hg (w573381.1 g)⟩
  exact ⟨L, _, _, j.toRingHom, a, hL, w977443, ha, fun c => j.commutes c⟩

theorem w009579 (hL : w208215.w691468) {L L' : Type} [Field L] [Algebra ℂ L] [Field L']
    [Algebra ℂ L'] (J : L →+* L') (w513829 : ∀ c : ℂ, J (algebraMap ℂ L c) = algebraMap ℂ L' c)
    (hC : w030724 ℂ L') (hg : w236986 ℂ L' ≤ 1) (u : Fin 4 → L) (hsum : ∑ i, u i = 0)
    (w713276 : ∀ i, u i ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (w592256 : ∃ i j, Transcendental ℂ (u i / u j)) (a : Fin 4 → L') (ha : ∀ i, a i ^ 8 = J (u i / u 0)) :
    w208215.w619517 fun i => J (u i / u 0) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 8)
  have w321604 : (algebraMap ℂ L' ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h0 : J (u 0 / u 0) = 1 := by rw [div_self (w713276 0), map_one]
  have w221939 : ∑ i, J (u i / u 0) = 0 := by
    rw [← map_sum, ← Finset.sum_div, hsum, zero_div, map_zero]
  have w144707 : w208215.w982453 ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
      fun i => J (u i / u 0) := by
    funext i
    fin_cases i <;> simp [w208215.w982453, mul_pow, w321604, ha, -map_div₀]
  have w286148 : ∀ i, i ≠ 0 → J (u i / u 0) ≠ -1 := by
    intro i hi h
    apply hoff 0 i (Ne.symm hi)
    have e : J ((u 0 + u i) / u 0) = 0 := by rw [add_div, map_add, h, h0, add_neg_cancel]
    exact (div_eq_zero_iff.1 ((map_eq_zero J).1 e)).resolve_right (w713276 0)
  have key := hL L' ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] hC hg ?_ ?_
  · rcases key with h | h | h | h
    · exfalso
      refine w286148 1 (by decide) ?_
      simp [mul_pow, w321604, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine w286148 2 (by decide) ?_
      simp [mul_pow, w321604, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine w286148 3 (by decide) ?_
      simp [ha, h0, -map_div₀] at h
      linear_combination h
    · rwa [w144707] at h
  · simp [mul_pow, w321604, ha, h0, -map_div₀]
    rw [Fin.sum_univ_four, h0] at w221939
    linear_combination w221939
  · rintro ⟨g, c, hc⟩
    obtain ⟨i, j, hij⟩ := w592256
    have w573381 : ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
        fun i => algebraMap ℂ L' (c i) * g := funext hc
    have hw : ∀ i, J (u i / u 0) = algebraMap ℂ L' (w208215.w982453 c i) * g ^ 8 := by
      intro i
      rw [← congrFun w144707 i, w573381]
      fin_cases i <;> simp [w208215.w982453, mul_pow]
    have hc0 : algebraMap ℂ L' (w208215.w982453 c 0) * g ^ 8 = 1 := by rw [← hw 0, h0]
    have w143865 : algebraMap ℂ L' (w208215.w982453 c 0) ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have hk : ∀ i, u i / u 0 = algebraMap ℂ L (w208215.w982453 c i / w208215.w982453 c 0) := by
      intro i
      apply J.injective
      rw [w513829, hw i, map_div₀, eq_div_iff w143865]
      linear_combination (algebraMap ℂ L' (w208215.w982453 c i)) * hc0
    apply hij
    rw [← div_div_div_cancel_right₀ (w713276 0) (u i) (u j), hk i, hk j, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem w626271 {R R' : Type} [Field R] [Field R'] (f : R →+* R') {u : Fin 4 → R}
    (h : w208215.w619517 u) : w208215.w619517 fun i => f (u i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  refine ⟨σ, f α, f A, f B, f C, f E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_ofNat]
  · rw [← map_pow, h2]
  · rw [← map_pow, h3]
  · rw [← map_pow, h4, map_neg]
  · rw [← map_pow, h5, map_neg]
  · simp only [← map_pow, ← map_add, ← map_mul, w911673]
  · simp only [← map_pow, ← map_add, ← map_mul, h7]

theorem w381516 {R : Type} [Field R] {w u : Fin 4 → R} (β : R)
    (hw : ∀ i, β ^ 8 * w i = u i) (h : w208215.w619517 w) : w208215.w619517 u := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  refine ⟨σ, α, β * A, β * B, β * C, β * E, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, h2, hw]
  · rw [mul_pow, h3, hw]
  · rw [mul_pow, h4, mul_neg, hw]
  · rw [mul_pow, h5, mul_neg, hw]
  · linear_combination β ^ 2 * w911673
  · linear_combination β ^ 2 * h7

theorem w634250 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (w : Fin 4 → L)
    (h : w208215.w619517 fun i => algebraMap L L' (w i)) :
    w208215.w619517 fun i => algebraMap L (algebraicClosure L L') (w i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  have hm : ∀ (x : L') (c : L), (x ^ 8 = algebraMap L L' c ∨ x ^ 8 = -algebraMap L L' c) →
      x ∈ algebraicClosure L L' := by
    intro x c hx
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 8) (by norm_num) ?_
    rcases hx with hx | hx <;> rw [hx]
    · exact isIntegral_algebraMap
    · exact isIntegral_algebraMap.neg
  have hα : α ∈ algebraicClosure L L' := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
    rw [h1, ← map_ofNat (algebraMap L L') 2]
    exact isIntegral_algebraMap
  have hA := hm A _ (Or.inl h2)
  have hB := hm B _ (Or.inl h3)
  have hC := hm C _ (Or.inr h4)
  have hE := hm E _ (Or.inr h5)
  refine ⟨σ, ⟨α, hα⟩, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨E, hE⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Subtype.val_injective <;> simp [h1, h2, h3, h4, h5, w911673, h7] <;>
    exact (map_ofNat (algebraicClosure L L').val 2).symm

theorem w305949 {L L' : Type} [Field L] [Field L'] (J : L →+* L') (u : Fin 4 → L)
    (hu : u 0 ≠ 0) (h : w208215.w619517 fun i => J (u i / u 0)) :
    w208215.w619517 fun i => algebraMap L (AlgebraicClosure L) (u i) := by
  let _ := J.toAlgebra
  have h' : w208215.w619517 fun i => algebraMap L L' (u i / u 0) := h
  have hM := w634250 _ h'
  let φ : algebraicClosure L L' →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have h2 := w626271 φ.toRingHom hM
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (u 0))
    (n := 8) (by norm_num)
  refine w381516 β (fun i => ?_) h2
  rw [hβ, ← map_mul, mul_div_cancel₀ _ hu]

end w559730

theorem w444206 : w003204 := by
  intro hG hDf hA hE w553929 hL L _ _ u hC hg hsum w713276 hoff w592256 hat
  rcases hG ℂ L hC hg (w559730.w850500 hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, w207706⟩
  · obtain ⟨i, k, hik⟩ := w592256
    have tt := w559730.w821604 t _ ht hik
    obtain ⟨g, P, hg0, h0, hcop, w220496⟩ := w559730.w663883 t ht tt u w713276
    obtain ⟨s1, s2, w624511, w886459, w407511⟩ := w559730.w694856 t tt u hsum hoff ⟨i, k, hik⟩ hat g P hg0
      h0 hcop w220496 (w559730.w359368 t ht tt) (w559730.w107772 t ht tt)
    exact (w559730.w303201 hDf P h0 s1 s2 hcop w624511 w886459 w407511).elim
  · obtain ⟨φ⟩ := w559730.w808991
    obtain ⟨F, _, _, D, j, -, -, q, hj, -, -, w557215⟩ := hA 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 w207706
    obtain ⟨w087246, w105579, w358612⟩ := q rfl
    have w740315 := w559730.w252303 j φ.toRingHom hj u w713276 hat
    have inj := j.injective
    have w333840 : w559789.w897359 D (fun i => j (u i)) := by
      refine ⟨?_, fun i => (map_ne_zero j).2 (w713276 i), fun i k hik => ?_, ?_⟩
      · rw [← map_sum, hsum, map_zero]
      · rw [← map_add]; exact (map_ne_zero j).2 (hoff i k hik)
      · obtain ⟨i, k, hik⟩ := w592256
        refine ⟨i, k, fun h0 => hik ?_⟩
        obtain ⟨c, hc⟩ := w087246.ker _ h0
        rw [← map_div₀] at hc
        have e1 : u i / u k = algebraMap ℂ L (φ.symm c) := inj (by rw [hc, hj]; simp)
        rw [e1]; exact isAlgebraic_algebraMap _
    have w376869 := hE (PadicAlgCl 2) F D (fun i => j (u i)) w333840 w087246 w105579 w358612 w740315
    obtain ⟨v, w573381, hv1⟩ := w559730.w310726 hC j w557215
    obtain ⟨L', _, _, j', a, hC', hg', ha, hj'⟩ := w559730.w298146 w553929 φ D w105579 w087246
      (fun i => j (u i)) (fun i => (map_ne_zero j).2 (w713276 i)) w376869 v w573381 hv1
    have w513829 : ∀ c : ℂ, (j'.comp j) (algebraMap ℂ L c) = algebraMap ℂ L' c := fun c => by
      rw [RingHom.comp_apply, hj]; exact hj' c
    have w408410 := w559730.w009579 hL (j'.comp j) w513829 hC' hg' u hsum w713276 hoff w592256 a
      (fun i => by simp only [ha, RingHom.comp_apply, map_div₀])
    exact w559730.w305949 (j'.comp j) u (w713276 0) w408410

end w439130.w165290
