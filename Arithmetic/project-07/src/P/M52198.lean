module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups WithZero

private lemma w279128 {R : Type} [Field R] (v : Valuation R ℤᵐ⁰)
    (a : v.valuationSubring) :
    IsLocalRing.residue v.valuationSubring a = 0 ↔ v a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma w209569 {R : Type} [Field R] (v : Valuation R ℤᵐ⁰) {l : ℕ} (hl : l.Prime)
    (w013595 : v (l : R) < 1) : CharP (IsLocalRing.ResidueField v.valuationSubring) l := by
  rw [CharP.charP_iff_prime_eq_zero hl]
  have h := (w279128 v (l : v.valuationSubring)).2 (by simpa using w013595)
  simpa using h

private lemma w791975 {k : Type} [CommRing k] {l : ℕ} [CharP k l] (F : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2) :
    F.map (Int.castRingHom k) = -(X ^ l - X) ^ 2 := by
  have : Int.castRingHom k = (ZMod.castHom (dvd_refl l) k).comp (Int.castRingHom (ZMod l)) :=
    RingHom.ext_int _ _
  rw [this, ← Polynomial.map_map, hF]
  simp

private lemma w883796 {R : Type} [Field R] (v : Valuation R ℤᵐ⁰) {l : ℕ} (hl : l.Prime)
    (w013595 : v (l : R) < 1) (F : ℤ[X]) (hF : F.map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2)
    (S : Multiset v.valuationSubring) (hS0 : S ≠ 0)
    (hS : F.map (Int.castRingHom v.valuationSubring) = -(S.map fun s => X - C s).prod)
    (x : v.valuationSubring) :
    ∃ s ∈ S, v ((x - s : v.valuationSubring) : R) ^ 2 ≤
      v (((F.map (Int.castRingHom v.valuationSubring)).eval x : v.valuationSubring) : R) := by
  classical
  have := w209569 v hl w013595
  set res := IsLocalRing.residue v.valuationSubring with hres
  have w418967 : ((S.map res).map fun a => X - C a).prod = (X ^ l - X) ^ 2 := by
    have h1 := congrArg (Polynomial.map res) hS
    rw [Polynomial.map_map,
      (RingHom.ext_int _ _ : res.comp (Int.castRingHom v.valuationSubring) = Int.castRingHom _),
      w791975 F hF, Polynomial.map_neg, Polynomial.map_multiset_prod, Multiset.map_map,
      neg_inj] at h1
    rw [h1, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ => ?_
    simp
  have w725415 : (S.filter fun a => res x = res a).card ≤ 2 := by
    rw [← Multiset.count_map (⇑res) S (res x), ← Polynomial.roots_multiset_prod_X_sub_C (S.map res),
      w418967, Polynomial.count_roots]
    have hsep : (X ^ l - X : Polynomial (IsLocalRing.ResidueField v.valuationSubring)).Separable :=
      galois_poly_separable l l dvd_rfl
    rw [pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hsep.ne_zero hsep.ne_zero)]
    have := Polynomial.rootMultiplicity_le_one_of_separable hsep (res x)
    omega
  set f : v.valuationSubring → ℤᵐ⁰ := fun s => v ((x - s : v.valuationSubring) : R) with hf
  have w728137 : v (((F.map (Int.castRingHom v.valuationSubring)).eval x : v.valuationSubring) : R) =
      (S.map f).prod := by
    rw [hS, eval_neg, eval_multiset_prod, Multiset.map_map]
    have : (((-(S.map (eval x ∘ fun s => X - C s)).prod : v.valuationSubring)) : R) =
        -(v.valuationSubring.subtype (S.map (eval x ∘ fun s => X - C s)).prod) := rfl
    rw [this, Valuation.map_neg, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun s _ => by simp [hf]
  obtain ⟨s₀, hs₀, w159613⟩ := S.toFinset.exists_min_image f (by simpa using hS0)
  rw [Multiset.mem_toFinset] at hs₀
  refine ⟨s₀, hs₀, ?_⟩
  rw [w728137, ← Multiset.filter_add_not (fun a => res x = res a) S, Multiset.map_add,
    Multiset.prod_add]
  have w399561 : f s₀ ≤ 1 := (x - s₀).2
  have w313712 : ((S.filter fun a => ¬ res x = res a).map f).prod = 1 := by
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    rw [Multiset.mem_filter] at ha
    refine le_antisymm (x - a).2 (not_lt.1 fun hlt => ha.2 ?_)
    have := (w279128 v (x - a)).2 hlt
    rw [map_sub, sub_eq_zero] at this
    exact this
  rw [w313712, mul_one]
  calc f s₀ ^ 2 ≤ f s₀ ^ (S.filter fun a => res x = res a).card :=
        pow_le_pow_right_of_le_one' w399561 w725415
    _ = f s₀ ^ ((S.filter fun a => res x = res a).map f).card := by rw [Multiset.card_map]
    _ ≤ _ := Multiset.pow_card_le_prod fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
        exact w159613 a (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_filter ha))

private lemma w619550 {K L M : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field M] [NumberField M] [Algebra L M]
    (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M))
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : K,
      w'.valuation M (algebraMap L M (algebraMap K L x)) = q.valuation K x ^ e := by
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  refine ⟨q.asIdeal.ramificationIdx' w.asIdeal * w.asIdeal.ramificationIdx' w'.asIdeal,
    mul_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ q.ne_bot)
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ w.ne_bot), fun x => ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w,
    pow_mul]

private lemma w645591 {K : Type} [Field K] [NumberField K] {l : ℕ} (hl : l.Prime)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (x : (q.valuation K).valuationSubring) :
    IsLocalRing.residue _ x ^ l = IsLocalRing.residue _ x := by
  obtain ⟨a, ha⟩ := q.exists_valuation_sub_lt_of_integer (K := K) x.2 1
  let b : (q.valuation K).valuationSubring := ⟨algebraMap (𝓞 K) K a, q.valuation_le_one a⟩
  have h1 : IsLocalRing.residue _ b = IsLocalRing.residue _ x := by
    rw [← sub_eq_zero, ← map_sub, w279128]
    simpa using ha
  have : q.asIdeal.IsMaximal := q.isMaximal
  have hfin : Nat.card (𝓞 K ⧸ q.asIdeal) = l := by
    rw [← hq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ q.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hfin]; exact hl.ne_zero)
  have : Fintype (𝓞 K ⧸ q.asIdeal) := Fintype.ofFinite _
  have w462571 : Ideal.Quotient.mk q.asIdeal (a ^ l) = Ideal.Quotient.mk q.asIdeal a := by
    rw [map_pow, ← hfin, Nat.card_eq_fintype_card]
    let := Ideal.Quotient.field q.asIdeal
    exact FiniteField.pow_card (Ideal.Quotient.mk q.asIdeal a)
  have hmem : a ^ l - a ∈ q.asIdeal := Ideal.Quotient.eq.1 w462571
  have h2 : IsLocalRing.residue _ b ^ l = IsLocalRing.residue _ b := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, w279128]
    have := (q.valuation_lt_one_iff_mem (K := K) (a ^ l - a)).2 hmem
    simpa [b] using this
  rw [← h1, h2]

private lemma w169667 {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (F : ℤ[X])
    (a : A) : g ((F.map (Int.castRingHom A)).eval a) = (F.map (Int.castRingHom B)).eval (g a) := by
  rw [eval_map, eval_map, hom_eval₂, RingHom.ext_int (g.comp _) (Int.castRingHom B)]

private lemma w787358 {K : Type} [Field K] [NumberField K] {l : ℕ}
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l) :
    q.valuation K (l : K) < 1 := by
  have := (q.valuation_lt_one_iff_mem (K := K) (l : 𝓞 K)).2
    (by simpa [hq] using Ideal.absNorm_mem q.asIdeal)
  simpa using this

private lemma w522720 {K : Type} [Field K] [NumberField K] {l : ℕ} (hl : l.Prime)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l) (F : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2) (j : K) (hj : q.valuation K j ≤ 1) :
    q.valuation K ((F.map (Int.castRingHom K)).eval j) < 1 := by
  have := w209569 _ hl (w787358 q hq)
  let x : (q.valuation K).valuationSubring := ⟨j, hj⟩
  have hres : IsLocalRing.residue _ ((F.map (Int.castRingHom _)).eval x) = 0 := by
    rw [w169667, w791975 F hF]
    simp [w645591 hl q hq x]
  have e : (((F.map (Int.castRingHom _)).eval x : (q.valuation K).valuationSubring) : K) =
      (F.map (Int.castRingHom K)).eval j :=
    w169667 (q.valuation K).valuationSubring.subtype F x
  rw [← e]
  exact (w279128 _ _).1 hres

private lemma w588939 {K : Type} [Field K] [NumberField K]
    (q : HeightOneSpectrum (𝓞 K)) {ϖ : K} (hϖ : w698702 q ϖ = 1) {y : K}
    (hy : q.valuation K y < 1) : q.valuation K y ≤ q.valuation K ϖ := by
  unfold w698702 at hϖ
  have h0 : q.valuation K ϖ ≠ 0 := by
    intro h
    rw [h, WithZero.log_zero] at hϖ
    simp at hϖ
  have w031505 : q.valuation K ϖ = WithZero.exp (-1) := by
    rw [← WithZero.exp_log h0]
    congr 1
    omega
  rcases eq_or_ne (q.valuation K y) 0 with h | h
  · rw [h]
    exact zero_le
  rw [w031505, ← WithZero.exp_log h, WithZero.exp_le_exp]
  have : WithZero.log (q.valuation K y) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h]
    simpa using hy
  omega

private lemma w062869 (w423081 : w871048) {l : ℕ} (hl : l.Prime) (F : ℤ[X])
    (hF : ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ w927908 l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (w949631 τ) = ∏ x ∈ w927908 l, (w949631 τ - w949631 (pt x)))
    (z : ℂ) (hz : (F.map (Int.castRingHom ℂ)).eval z = 0) :
    ∃ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l ∧ w891620 A τ₀ τ₀ ∧ w949631 τ₀ = z := by
  obtain ⟨τ, rfl⟩ := w423081.1 z
  let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ + x.2.1) / x.2.2)
  have hpos : ∀ x ∈ w927908 l, 0 < x.1 ∧ 0 < x.2.2 ∧ x.1 * x.2.2 = l := by
    intro x hx
    simp only [w927908, Finset.mem_filter] at hx
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega, hx.2.1⟩
    rw [h, zero_mul] at hx
    exact hl.ne_zero hx.2.1.symm
  have w167635 : ∀ x ∈ w927908 l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2 := by
    intro x hx
    obtain ⟨ha, hd, -⟩ := hpos x hx
    have w588651 : 0 < (((x.1 : ℂ) * τ + x.2.1) / x.2.2).im := by
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re, coe_im,
        Complex.natCast_im, coe_re, zero_mul, add_zero]
      positivity
    simp only [pt]
    rw [ofComplex_apply_of_im_pos w588651]
  rw [hF τ pt w167635] at hz
  obtain ⟨x, hx, hx0⟩ := Finset.prod_eq_zero_iff.1 hz
  obtain ⟨g, hg⟩ := (w423081.2 τ (pt x)).1 (sub_eq_zero.1 hx0)
  obtain ⟨ha, hd, w437290⟩ := hpos x hx
  have w557112 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  have hden : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp only [Fin.isValue, Complex.add_im, Complex.mul_im, Complex.intCast_re, coe_im,
      Complex.intCast_im, coe_re, zero_mul, add_zero, Complex.zero_im, mul_eq_zero,
      Int.cast_eq_zero, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 w557112
      have h3 : g.1 1 1 = 0 := by simpa using h2
      rw [h3] at w557112
      simp at w557112
    · exact τ.im_pos.ne' h1
  have hσ : ((pt x : ℍ) : ℂ) * ((g.1 1 0 : ℂ) * τ + g.1 1 1) = g.1 0 0 * τ + g.1 0 1 := by
    have w594804 : (τ : ℂ) * g.1 1 0 + g.1 1 1 ≠ 0 := by rwa [mul_comm]
    rw [← hg, coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
  have w431856 : (x.2.2 : ℂ) * (pt x : ℂ) = x.1 * τ + x.2.1 := by
    have w579870 : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [w167635 x hx]
    field_simp
  refine ⟨pt x, !![(x.1 : ℤ) * g.1 1 1 - x.2.1 * g.1 1 0, x.2.1 * g.1 0 0 - x.1 * g.1 0 1;
    -(x.2.2 * g.1 1 0), x.2.2 * g.1 0 0], ?_, ⟨?_, ?_⟩, (sub_eq_zero.1 hx0).symm⟩
  · rw [Matrix.det_fin_two_of]
    have : ((x.1 : ℤ) * x.2.2) = l := by exact_mod_cast w437290
    linear_combination ((x.1 : ℤ) * x.2.2) * w557112 + this
  · rw [Matrix.det_fin_two_of]
    have : ((x.1 : ℤ) * x.2.2) = l := by exact_mod_cast w437290
    have : (0 : ℤ) < l := by exact_mod_cast hl.pos
    nlinarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination (x.1 : ℂ) * hσ - ((g.1 0 0 : ℂ) - g.1 1 0 * (pt x : ℂ)) * w431856

theorem w608637 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (l : ℕ) (hl : l.Prime)
    (w356582 : 5 ≤ l) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (w976501 : ιM.comp (algebraMap L M) = ι)
    (w672386 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → w891620 A τ₀ τ₀ →
      ∃ x : M, ιM x = w949631 τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : w698702 q ϖ = 1) (j : K)
    (hj : j = 0 ∨ j = 1728 ∨ (w698702 q j = 0 ∧ w698702 q (j - 1728) = 0)) :
    ∃ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A.det = l ∧ w891620 A τ₀ τ₀ ∧
      ιM j₀ = w949631 τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L j) - j₀) ^ 2) ≤ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) := by
  classical
  obtain ⟨F, w795580, hlead, w245098, w028406⟩ := hT.w688432 l hl
  obtain ⟨e, he, w107972⟩ := w619550 q w hw w' hw'
  set v := w'.valuation M with w573381
  set ψ : K →+* M := (algebraMap L M).comp (algebraMap K L) with hψ
  have hj1 : q.valuation K j ≤ 1 := by
    rcases hj with rfl | rfl | ⟨hj0, -⟩
    · simp
    · have := q.valuation_le_one (K := K) (1728 : 𝓞 K)
      exact_mod_cast this
    · unfold w698702 at hj0
      rcases eq_or_ne (q.valuation K j) 0 with h | h
      · rw [h]
        exact zero_le
      rw [← WithZero.exp_log h, neg_eq_zero.1 hj0, WithZero.exp_zero]
  have w504469 := w588939 q hϖ (w522720 hl q hq F w245098 j hj1)
  have w013595 : v (l : M) < 1 := by
    have h := w107972 (l : K)
    simp only [map_natCast] at h
    rw [w573381, h]
    have hlt := w787358 q hq
    exact lt_of_le_of_lt (pow_le_pow_right_of_le_one' hlt.le (Nat.one_le_iff_ne_zero.2 he))
      (by simpa using hlt)
  have w361038 : v (ψ j) ≤ 1 := by
    rw [w573381, hψ, RingHom.comp_apply, w107972]
    exact pow_le_one' hj1 e
  have w498977 : v ((F.map (Int.castRingHom M)).eval (ψ j)) ≤ v (ψ ϖ) := by
    rw [← w169667 ψ F j, w573381, hψ, RingHom.comp_apply, RingHom.comp_apply, w107972, w107972]
    exact pow_le_pow_left' w504469 e
  set w609625 := F.map (Int.castRingHom ℂ) with hFc
  have w493163 : w609625.leadingCoeff = -1 := by
    rw [hFc, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by simp [hlead]), hlead]
    simp
  have w546202 : w609625.natDegree = 2 * l := by
    rw [hFc, natDegree_map_of_leadingCoeff_ne_zero _ (by simp [hlead]), w795580]
  have w639701 : w609625 ≠ 0 := fun h => by simp [h] at w493163
  have w432456 : ∀ z ∈ w609625.roots, ∃ y : v.valuationSubring, ιM y = z := by
    intro z hz
    rw [mem_roots w639701, IsRoot.def] at hz
    obtain ⟨τ₀, A, hA, hC, hτ⟩ := w062869 hT.w084097 hl F w028406 z hz
    obtain ⟨m, hm⟩ := w672386 τ₀ A hA hC
    have hm0 : (F.map (Int.castRingHom M)).eval m = 0 := by
      apply ιM.injective
      rw [w169667, hm, hτ, map_zero, ← hz]
    have hint : IsIntegral ℤ m := by
      refine ⟨-F, ?_, ?_⟩
      · rw [Monic, leadingCoeff_neg, hlead, neg_neg]
      · rw [eval₂_neg, algebraMap_int_eq, ← eval_map, hm0, neg_zero]
    have hm1 : v m ≤ 1 := w'.valuation_le_one (K := M) (⟨m, hint⟩ : 𝓞 M)
    exact ⟨⟨m, hm1⟩, hm.trans hτ⟩
  let g : ℂ → v.valuationSubring := fun z =>
    if h : ∃ y : v.valuationSubring, ιM y = z then h.choose else 0
  have hg : ∀ z ∈ w609625.roots, ιM (g z) = z := fun z hz => by
    have h := w432456 z hz
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  set S := w609625.roots.map g with w677583
  have w885684 : S.map (fun s : v.valuationSubring => ιM (s : M)) = w609625.roots := by
    rw [w677583, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id w609625.roots]
    exact Multiset.map_congr rfl fun z hz => hg z hz
  have hS : F.map (Int.castRingHom v.valuationSubring) = -(S.map fun s => X - C s).prod := by
    apply Polynomial.map_injective (ιM.comp v.valuationSubring.subtype)
      (ιM.injective.comp Subtype.val_injective)
    rw [Polynomial.map_map, RingHom.ext_int
        ((ιM.comp v.valuationSubring.subtype).comp (Int.castRingHom _)) (Int.castRingHom ℂ), ← hFc,
      Polynomial.map_neg, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := w609625)
      IsAlgClosed.card_roots_eq_natDegree, w493163, ← w885684, Multiset.map_map]
    rw [map_neg, map_one, neg_one_mul]
    congr 2
    exact Multiset.map_congr rfl fun s _ => by simp
  have hS0 : S ≠ 0 := by
    intro h
    have := congrArg Multiset.card h
    rw [w677583, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, w546202] at this
    simp only [Multiset.card_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      at this
    exact hl.ne_zero this
  obtain ⟨s, hs, hle⟩ := w883796 v hl w013595 F w245098 S hS0 hS ⟨ψ j, w361038⟩
  have w954150 : w609625.eval (ιM s) = 0 := by
    have : ιM s ∈ w609625.roots :=
      w885684 ▸ Multiset.mem_map_of_mem (fun s : v.valuationSubring => ιM (s : M)) hs
    exact (mem_roots w639701).1 this
  obtain ⟨τ₀, A, hA, hC, hτ⟩ := w062869 hT.w084097 hl F w028406 (ιM s) w954150
  refine ⟨τ₀, A, s, hA, hC, hτ.symm, ?_⟩
  have e1 : (((F.map (Int.castRingHom _)).eval (⟨ψ j, w361038⟩ : v.valuationSubring) :
      v.valuationSubring) : M) = (F.map (Int.castRingHom M)).eval (ψ j) :=
    w169667 v.valuationSubring.subtype F _
  rw [e1] at hle
  rw [map_pow]
  exact hle.trans w498977

end w387988
