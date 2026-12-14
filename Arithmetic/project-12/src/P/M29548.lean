import P.M03121

noncomputable section

namespace w439130.w559789.Field

open Classical MvPolynomial w439130.w469703 w439130.w057554 w439130.w559789.w451509 IntermediateField NumberField Height Module
open IsDedekindDomain w208215

namespace w480564

def w222568 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  w877358 ℂ v ∧ ∃ t, w875373 (v t) = 1

def w090178 (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ w875373 (v (v957874 c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / v490912 (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (w875373 (v (Polynomial.aeval x f))).toNat

theorem w885394 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y : L} (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) :
    ∀ P : Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem w999443 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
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
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7 : v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have w376869 := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at w376869
  exact (mul_lt_one_of_lt_of_le h1 h7).ne w376869

theorem w850500 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : w030724 k L) :
    (v566686 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => w999443 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem w510989 {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let w886916 := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let w302779 := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ w886916 := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ w886916 := Algebra.toModule
  let : SMul F⟮t⟯ w886916 := Algebra.toSMul
  let : Algebra F⟮t₀⟯ w302779 := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ w302779 := Algebra.toModule
  let : SMul F⟮t₀⟯ w302779 := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ w886916 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional w886916 L := by
    unfold w886916
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ w302779 L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ w302779 L
  have : IsScalarTower F⟮t⟯ w886916 L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ w886916 L

theorem w124822 {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem w957465 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  unfold w553964 at hl
  unfold w875373 at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl

theorem w827224 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  w957465 (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (w573381.1 _) (w573381.2 c)

theorem w570821 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, w827224 w573381 hc, one_mul]

theorem w510755 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (w570821 w573381 _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem w486233 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (w008990 : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have w846707 : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have w800715 : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ w846707) (fun i hi => ?_)
    refine (w570821 w573381 _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, w827224 w573381]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ w800715),
    htop] at w008990
  exact absurd w008990 (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem w644975 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {t : L} (w038255 : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact w510755 w573381 w038255 p
  obtain ⟨p, w527694, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have w055743 : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero w527694] at hn
    simp [hn] at hp
  have w800715 : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ w055743) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [w527694.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ w800715)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ w055743 this.symm

theorem w237737 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (w573381 : w222568 v) (w008990 : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have w190203 : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have w038255 := w486233 w573381.1 t q w190203 w008990
  have hB := w644975 w573381.1 w038255
  refine ⟨hB, ?_⟩
  obtain ⟨w810407, hbq⟩ := w124822 t q
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra w713276
    rw [not_or] at w713276
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 w713276.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 w713276.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : w810407 ∈ P := by
      show v (w810407 : L) < 1
      rw [hbq]
      exact w008990
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact w008990


theorem w547129 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have : IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA : IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩

theorem w898832 {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
    [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a : B, a ≠ 0 → ∃ n : ℕ, ∃ c d : B, c ∉ P ∧ d ∉ P ∧ a * d = c * p₀ ^ n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1 : algebraMap B (Localization.AtPrime P) p₀ =
        ϖ * algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]

theorem w805634 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : w553964 γ = w553964 δ)
    (ho : w875373 γ = w875373 δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold w553964 at hl
  unfold w875373 at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem w099382 {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : w875373 (γ ^ k) = k * w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem w678302 {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : w553964 γ = 0) : 0 < w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold w553964 at hl
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem w235340 : w875373 (1 : Γ) = 0 := by
  unfold w875373
  rw [dif_neg one_ne_zero]
  rfl

theorem w530008 {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
    (hB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra w713276
    rw [not_or] at w713276
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 w713276.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 w713276.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem w695630 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (w573381 : w222568 v) (hw : w222568 w)
    (w847921 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, w634891, w617340, -⟩ := w547129 t ht hfd
  obtain ⟨P, hPp, w403388⟩ := w530008 w847921
  have w106157 : ∀ b, b ∈ P ↔ w b < 1 := fun b => (w403388 b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (w847921 b) (not_lt.1 (fun h => hb ((w403388 b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((w106157 b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := w573381.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [w875373] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact w055743)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, w235340] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, w185249, hrep⟩ := w898832 P hP0
  have w462571 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n : ℕ, v b = v p₀ ^ n ∧ w b = w p₀ ^ n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b : L) * d = c * (p₀ : L) ^ n := by
      have := congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have w042980 : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := w462571 a ha0
    obtain ⟨m, hm1, w304552⟩ := w462571 b w055743
    have w961853 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast w185249)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast w185249)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ w961853, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 w304552
  have w961853 : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast w185249)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast w185249)
  have w088828 : ∀ u : Valuation L Γ, w222568 u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → w875373 (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have w846707 : t₁ ≠ 0 := by
      rintro rfl
      simp [w875373] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ w846707
    rw [hk, w099382 h0] at ht₁
    have hpos := w678302 h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine w805634 w961853 hw0 (by rw [w573381.1.1, hw.1.1]) ?_
    rw [w088828 v w573381 w961853 ((w403388 p₀).1 hp₀) (fun x hx => (w042980 x hx).imp fun _ h => h.1),
      w088828 w hw hw0 ((w106157 p₀).1 hp₀) (fun x hx => (w042980 x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, w578897, w053627⟩ := w042980 x hx
    rw [w578897, w053627, hg]

def w362682 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem w729558 : Monotone w362682 := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem w821357 (y : WithZero (Multiplicative ℤ)) :
    w553964 (WithZero.map' w362682 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [w553964]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold w553964
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem w179344 (a : Multiplicative ℤ) :
    w875373 (WithZero.map' w362682 (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem w119219 {γ : Γ} (hγ : γ ≠ 0) (hl : w553964 γ = 0) : γ ≤ 1 ↔ 0 ≤ w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold w553964 at hl
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem w052720 {γ : Γ} (hγ : γ ≠ 0) (hl : w553964 γ = 0) : γ < 1 ↔ 0 < w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold w553964 at hl
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem w982134 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, w222568 v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ w875373 (v b)) := by
  obtain ⟨-, w634891, w617340, -⟩ := w547129 t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' w362682) (WithZero.map'_mono w729558)
  have hlg : ∀ x, w553964 (v x) = 0 := fun x => w821357 _
  have w847921 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' w362682 (P'.intValuation b) := fun b => by
    show WithZero.map' w362682 (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have w462571 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ w875373 (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, w847921, ← ha,
      w179344, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have w842649 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [w119219 (w842649 b hb) (hlg _)]
      have := (w462571 b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, w462571⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [w875373]
    · obtain ⟨b₁, hb₁⟩ := w124822 t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := w124822 t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, w235340]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show w875373 (WithZero.map' w362682 _) = 1
    rw [hπ, WithZero.exp, w179344]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [w052720 (w842649 b hb) (hlg _), ← pow_one P, w462571 b hb 1]
      simp only [Nat.cast_one]
      omega


def w810609 {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem w321385 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, w634891, -, hfin⟩ := w547129 t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA : Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _

set_option maxHeartbeats 800000 in
theorem w712682 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * w810609 P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, w634891, w617340, hfin⟩ := w547129 t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB : Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h)
  let w255117 : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have w125346 : φ q = w255117 := rfl
  let w191004 : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {w255117}
  have w840784 : w191004 = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : w191004.IsMaximal := w840784 ▸ Ideal.map_isMaximal_of_equiv φ
  have w190203 : w255117 ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : w191004 ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact w190203
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have w200117 : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ w191004) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) w191004 φ w840784).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have w713750 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ w255117 := fun b hb => Subtype.ext hb
  have w010322 : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) w191004 =
        Ideal.span {algebraMap _ _ w255117} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      w191004 = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset w191004 (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver w191004 ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [w713750 b hb]
        have : w255117 ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self w255117
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset w191004 (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ w191004.ramificationIdx' P ∧ b ∉ P ^ (w191004.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [w713750 b hb]
    have w217862 : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) w191004 ≤ P ^ n ↔ algebraMap _ _ w255117 ∈ P ^ n :=
      fun n => by rw [w010322, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, w865778⟩ := w982134 t ht hfd P hPp hP0
    have w055743 :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) w255117 ≠ 0 :=
      fun h => w190203 (hAB (h.trans (map_zero _).symm))
    have w700477 : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) w191004 ≤ P ^ k → k ≤ n :=
      ⟨(w875373 (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) w255117))).toNat, fun k hk => by
        have := (w865778 _ w055743 k).1 ((w217862 k).1 hk)
        omega⟩
    refine ⟨(w217862 _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec w700477 _ ((w217862 _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find w700477] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset w191004 (integralClosure (Algebra.adjoin ℂ {t}) L),
      w810609 P = w191004.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ w191004) := Ideal.Quotient.field w191004
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ w191004) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ w191004) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ w191004) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ w191004) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ w191004) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ w191004) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ w191004) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ w191004)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ w191004), w200117, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset w191004 (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => w191004.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem w018516 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : w810609 P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := w321385 t ht hfd P hP hP0
  obtain ⟨-, w634891, -, -⟩ := w547129 t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem w584860 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ w222568 v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (w875373 (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have w221290 : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← w221290]
  obtain ⟨⟨t₀, h₀, w825738⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := w510989 t₀ t h₀ w825738 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := w712682 t ht hfd _ hq
  obtain ⟨w810407, hbq⟩ := w124822 t (Polynomial.X - Polynomial.C a)
  have w055743 : w810407 ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    w982134 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro w573381
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 w573381
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 w810407).2.2 (((hPs P).1 hP).2.2 w810407 hbq)
    · rintro ⟨w573381, w008990⟩
      obtain ⟨w847921, P, hPp, hP0, w158248, hc⟩ := w237737 t ht hfd _ hq v w573381 w008990
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, w158248⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine w695630 t ht hfd (V P) v (hV P hP).1 w573381
        (fun b => ((hV P hP).2.1 b).1) w847921 ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [w018516 t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP w810407 hbq
      have w456038 := ((hV P hP).2.2 w810407 w055743 (e P)).1 h1
      have w475049 : ¬ ((e P + 1 : ℕ) : ℤ) ≤ w875373 (V P w810407) := fun h =>
        h2 (((hV P hP).2.2 w810407 w055743 (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' w528567
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, w528567]

theorem w706684 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem w216524 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) : γ < 1 ↔ 0 < w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem w156873 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  w706684 _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (w573381.1 _) (w573381.2 c)

theorem w770744 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

def w849131 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem w452752 : w849131 (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem w454246 : w849131 (X 1) = Polynomial.X := by
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem w400093 (P : MvPolynomial (Fin 2) ℂ) :
    (w849131 P).natDegree = degreeOf 1 P := by
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem w829648 (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (w849131 P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [w849131, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P)
  by_cases h0 : Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1 : (Q.coeff (degreeOf 1 P)).totalDegree + degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2 : (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3 : (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]

theorem w595228 {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (w849131 Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (w849131 : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := w849131.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [w452752]
      · simp [w454246]
  exact RingHom.congr_fun this Q

theorem w916774 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have w717103 : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ w770744 Φ)
  set Ψ := w849131 Φ with hΨ
  have w544836 : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, w400093, w717103]
  obtain ⟨c, hc⟩ := w829648 Φ w717103.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, w544836, ← w717103]; exact hc
  have w759653 : Irreducible Ψ := (MulEquiv.irreducible_iff w849131).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply w759653.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set w951891 := Polynomial.C (Polynomial.C c⁻¹) * Ψ with w434792
  have w295639 : w951891.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have w646616 : Irreducible w951891 := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 w759653
  have hG : Irreducible (w951891.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (w295639.irreducible_iff_irreducible_map_fraction_map).1 w646616
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (w951891.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have w815787 : P.Monic := (w295639.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(w295639.map _).natDegree_map, w295639.natDegree_map, w434792,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), w544836]
  have w595624 : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, w434792,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, w595228, h0, mul_zero]
  have w159613 : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr w595624 w815787
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, w815787, w595624⟩
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← w159613,
    hPdeg]

theorem w878733 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ w875373 (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (w875373 (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, w120671, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    w916774 Φ hP.w403806.1 (hP.inf _ rfl).1 x y hx hxy w120671
  set w464974 := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x w464974 := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : w464974.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have w029106 : w464974 ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : w464974.roots.Nodup := Polynomial.nodup_roots hsep
  set S := w464974.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have w728137 : w464974 = Polynomial.C w464974.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := w464974) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, w877358 ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v w573381
    rw [hfx, w728137, map_mul, Polynomial.aeval_C, map_mul,
      w156873 v w573381 _ (Polynomial.leadingCoeff_ne_zero.2 w029106), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ w222568 v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (w875373 (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (w584860 hL x hx a).2
  choose w065508 w097701 using hA
  have w313712 : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, w877358 ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v w573381 h
    have hc := w156873 v w573381 (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have w691522 : ∀ a ∈ S, ∀ v ∈ w065508 a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v w573381
    obtain ⟨w974297, hva⟩ := ((w097701 a).1 v).1 w573381
    rw [hfv v w974297.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact w313712 a b (Finset.ne_of_mem_erase hb).symm v w974297.1 hva
  have hmem : ∀ v, v ∈ S.biUnion w065508 ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, w573381⟩
      refine ⟨(((w097701 a).1 v).1 w573381).1, ?_⟩
      rw [w691522 a ha v w573381]
      exact (((w097701 a).1 v).1 w573381).2
    · rintro ⟨w974297, hlt⟩
      rw [hfv v w974297.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((w097701 a).1 v).2 ⟨w974297, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint w065508 := by
    intro a _ b _ w713276
    refine Finset.disjoint_left.2 fun v w573381 hv' => ?_
    obtain ⟨w974297, hva⟩ := ((w097701 a).1 v).1 w573381
    exact (((w097701 b).1 v).1 hv').2.ne (w313712 a b w713276 v w974297.1 hva)
  refine ⟨S.biUnion w065508, hmem, fun v w573381 => ?_, ?_⟩
  · obtain ⟨w974297, hlt⟩ := (hmem v).1 w573381
    have w713276 : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨w464974, w029106, h⟩
    have := (w216524 _ w713276 (w974297.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ w065508 a, (w875373 (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (w097701 a).2]
      exact Finset.sum_congr rfl fun v w573381 => by rw [w691522 a ha v w573381]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def w166408 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w916246 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) : γ = w166408 (w875373 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold w553964 at hl
  unfold w875373 w166408
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem w531353 (a b : ℤ) : w166408 a ≤ w166408 b ↔ b ≤ a := by
  unfold w166408
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w782772 (a b : ℤ) :
    w166408 a * w166408 b = w166408 (a + b) := by
  unfold w166408
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem w206935 : w166408 0 = 1 := by
  unfold w166408
  simp
  rfl

theorem w982687 (k : ℕ) : w166408 1 ^ k = w166408 k := by
  induction k with
  | zero => simp [w206935]
  | succ k ih => rw [pow_succ, ih, w782772]; push_cast; rfl

theorem w275369 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v)
    (x : L) (hx : x ≠ 0) : v x = w166408 (w875373 (v x)) :=
  w916246 _ ((Valuation.ne_zero_iff v).mpr hx) (w573381.1 x)

theorem w562960 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [w275369 v w573381 _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), w573381.2 c, w206935]

theorem w391294 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [w562960 v w573381 c hc]

theorem w322248 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v)
    (π : L) (hπ : w875373 (v π) = 1) : π ≠ 0 ∧ v π = w166408 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [w875373] at hπ
  exact ⟨h0, by rw [w275369 v w573381 π h0, hπ]⟩

theorem w760915 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v)
    (π : L) (hπ : w875373 (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = w166408 n := ⟨_, w275369 v w573381 x h0⟩
  rw [(w322248 v w573381 π hπ).2, hn, w531353]
  rw [hn, ← w206935] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((w531353 _ _).mpr h)
  omega

theorem w193173 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v)
    (π : L) (hπ : w875373 (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = w166408 n := ⟨_, w275369 v w573381 x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(w322248 v w573381 π hπ).2, w982687, hn, w531353]
  omega

theorem w500429 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (π : L) (hπ : w875373 (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(w322248 v w573381 π hπ).2, w982687, w982687, w531353]
  exact_mod_cast hab

theorem w187679 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (π : L) (hπ : w875373 (v π) = 1) : v π < 1 := by
  rw [(w322248 v w573381 π hπ).2, ← w206935]
  refine lt_of_le_of_ne ((w531353 _ _).mpr (by norm_num)) (fun e => ?_)
  have := (w531353 0 1).mp e.ge
  omega

def w564806 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w877358 ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := w391294 v w573381 c

theorem w923398 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : w564806 v w573381) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : w564806 v w573381) g : w564806 v w573381) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (w564806 v w573381).val _ g).symm
  rw [← e]
  exact h

def w519316 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem w497474 {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    w519316 p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [w519316]

theorem w399265 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (w519316 p0 y P) = w519316 (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem w103815 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (w519316 x y P) ≤ 1 := by
  have h := (w519316 (⟨x, hx⟩ : w564806 v w573381) ⟨y, hy⟩ P).2
  have e := w399265 (w564806 v w573381).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : w519316 x y P =
      ((w519316 (⟨x, hx⟩ : w564806 v w573381) ⟨y, hy⟩ P : w564806 v w573381) : L) :=
    e.symm
  rw [e2]
  exact h

theorem w456989 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (w519316 p0 x P - w519316 p0 y P) ≤ v (x - y) := by
  set O := w564806 v w573381
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, w519316 p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := w399265 O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem w776914 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (π : L) (hπ : w875373 (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨w452736, -⟩ := w322248 v w573381 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr w452736)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := w760915 v w573381 π hπ _ hg
    have w840514 : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, w840514, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, w840514]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem w850297 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (w573381 : w877358 ℂ v) (π : L) (hπ : w875373 (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨w452736, -⟩ := w322248 v w573381 π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr w452736)
  have hϖ := w187679 v w573381 π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => w923398 v w573381 π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have w554030 := Polynomial.X_mul_divX_add G
    have w000881 : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← w554030]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have w197245 : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← w554030]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have w428071 : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using w500429 v w573381 π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [w000881]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans w428071) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [w562960 v w573381 _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [w000881, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [w197245, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem w716709 (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (w519316 p0 y P) = w519316 p0 y P' * δ p0 +
        w519316 p0 y (Polynomial.derivative P) * δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [w519316, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem w410516 {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨w047994, s1, hs1, e1⟩ := hp
    obtain ⟨w260135, s2, w344415, e2⟩ := hq
    refine ⟨Polynomial.C s2 * w047994 + Polynomial.C s1 * w260135, s1 * s2, by simp [hs1, w344415], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.2
    by_cases hs : Polynomial.aeval π s = 0
    · have hc : c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem w280564 {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), w519316 π u P = 0 ∧
      w519316 π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ w519316 π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := w410516 π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : w519316 π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [w519316, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, w577635, w773064⟩ := Nat.find_spec hex
  refine ⟨P, w577635, fun hd => ?_⟩
  have w143865 : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, w497474] at w577635
    apply hπ
    refine ⟨P.coeff 0, ?_, w577635⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have w579870 : Polynomial.derivative P ≠ 0 :=
    fun h => w143865 (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← w773064]
    exact Polynomial.natDegree_derivative_lt w143865
  exact Nat.find_min hex hlt ⟨_, w579870, hd, rfl⟩

theorem w881530 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) (v : Valuation L Γ)
    (w573381 : w222568 v) (π : L) (hπ : w875373 (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have w618899 : w877358 ℂ v := w573381.1
  have hϖ := w187679 v w618899 π hπ
  have w237831 : v π ≤ 1 := le_of_lt hϖ
  have w628411 : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := w618899.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (w584860 hL π w628411 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    w999443 v (fun c hc => w562960 v w618899 c hc) w628411 hϖ hw
  obtain ⟨P, hP0, w513159⟩ := w280564 π w628411 hfin u
  obtain ⟨c, hc⟩ := w193173 v w618899 π hπ _ w513159
  obtain ⟨U, hU⟩ := w776914 v w618899 π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := w716709 P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have w494636 : v (Polynomial.aeval π U) ≤ 1 := w923398 v w618899 π w237831 U
  have w585692 : ∀ R, Polynomial.aeval π (w519316 Polynomial.X U R) =
      w519316 π (Polynomial.aeval π U) R := by
    intro R
    have := w399265 (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (w519316 Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [w585692, ← sub_zero (w519316 π (Polynomial.aeval π U) P), ← hP0]
    refine (w456989 v w618899 π _ u w237831 w494636 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have w049608 := w850297 v w618899 π hπ c _ hQ
  rw [hBc, map_add, map_mul, w585692, w585692] at w049608
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    w923398 v w618899 π w237831 _
  have ha := w456989 v w618899 π u _ w237831 hu w494636 P'
  have hb := w456989 v w618899 π u _ w237831 hu w494636 (Polynomial.derivative P)
  have w462571 : v π ^ (c + 1) ≤ v π ^ c := w500429 v w618899 π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := w519316 π u P'
  set b := w519316 π u (Polynomial.derivative P)
  set a' := w519316 π (Polynomial.aeval π U) P'
  set b' := w519316 π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) w049608)
    · exact (ha.trans hU).trans w462571
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans w462571)
  have w055743 : b ≠ 0 := w513159
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have w036682 : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ w055743
    linear_combination (-1 : L) * hLc + D π * e1
  rw [w036682, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr w055743)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem w870651 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [w553964] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [w875373] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem w501523 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (w573381 : w222568 v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [w870651 _ h0 (w573381.1.1 _) (w573381.1.2 c)]

theorem w193476 (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g : Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]

theorem w573865 {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := w193476 ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have w324675 : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have w090914 : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let : Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE : ∀ u : ℂ⟮x⟯, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc : ∀ c : ℂ, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, w324675, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, w090914, map_one]

theorem w908026 {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
    (hF : F x = 0) : ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0 : IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle : ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc

theorem w165151 {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := w908026 x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu : IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2 : F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem w168510 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ w097822 ℂ L, ∀ v : Valuation L Γ, w222568 v → ∀ π : L, w875373 (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (w584860 hL x hx 0).1
  refine ⟨w573865 x hx, fun E hE => ?_⟩
  have w575570 : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := w165151 x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have w759487 : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [w575570 u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) w759487
    simpa using this
  intro ω hω v w573381 π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (w501523 v w573381 c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (w881530 hL v w573381 π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (w501523 v w573381 a)).trans hb

theorem w680952 {γ : Γ} (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : w875373 γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem w469435 {γ : Γ} (hl : w553964 γ = 0) (ho : w875373 γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem w087959 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w222568 v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine w680952 ?_ (w573381.1.1 _) (w573381.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem w760344 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w222568 v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (w087959 w573381 c hc).le

theorem w963796 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L)
    {v : Valuation L Γ} (w573381 : w222568 v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := w573381.2
  have w237831 : v π < 1 := w469435 (w573381.1.1 π) hπ
  have w592256 : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := w573381.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (w584860 hL π w592256 0).1
  exact w999443 v (fun c hc => w087959 w573381 c hc) w592256 w237831 hz

theorem w658548 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) (v : Valuation L Γ)
    (w573381 : w222568 v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 w253539 : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, w253539] P = 0 := by
  obtain ⟨x0, hx0⟩ := w963796 hL w573381 x hx
  obtain ⟨w253539, hy0⟩ := w963796 hL w573381 y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have w808970 : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, w253539] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] p) *
              (![x, y] i - algebraMap ℂ L (![x0, w253539] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, w253539] i)) :=
              mul_le_mul' (w760344 w573381 _) le_rfl
          _ < 1 := by rw [one_mul]; exact w808970 i
  refine ⟨x0, w253539, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra w713276
    have e1 := w087959 w573381 _ w713276
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, w253539] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def w565265 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w533952 (k : ℤ) : w875373 (w565265 k) = k := by
  unfold w875373 w565265
  simp

theorem w640247 (k l : ℤ) : w565265 k < w565265 l ↔ l < k := by
  unfold w565265
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem w892906 (k l : ℤ) :
    w565265 (k + l) = w565265 k * w565265 l := by
  unfold w565265
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem w335029 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : v a = w565265 (w875373 (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := w573381.1 a
  rw [← hz] at hlg ⊢
  unfold w553964 at hlg
  unfold w875373 w565265
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem w197831 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (v (a * b)) = w875373 (v a) + w875373 (v b) := by
  rw [map_mul, w335029 w573381 ha, w335029 w573381 hb, ← w892906]
  simp only [w533952]

theorem w168997 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ w875373 (v b) < w875373 (v a) := by
  rw [w335029 w573381 ha, w335029 w573381 hb, w640247, w533952,
    w533952]

theorem w390963 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ w875373 (v b) ≤ w875373 (v a) := by
  rw [← not_lt, ← not_lt, w168997 w573381 hb ha]

theorem w925696 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ w875373 (v a) = w875373 (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [w335029 w573381 ha, w335029 w573381 hb, h]

theorem w445004 : w875373 (1 : Γ) = 0 := by
  have : (1 : Γ) = w565265 0 := by
    unfold w565265
    simp
    rfl
  rw [this, w533952]

theorem w007907 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < w875373 (v a) := by
  have h := w168997 w573381 ha one_ne_zero
  rwa [map_one, w445004] at h

theorem w611841 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ w875373 (v a) := by
  have h := w390963 w573381 ha one_ne_zero
  rwa [map_one, w445004] at h

theorem w221825 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ w875373 (v a) = 0 := by
  have h := w925696 w573381 ha one_ne_zero
  rwa [map_one, w445004] at h

theorem w510010 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : w875373 (v (a ^ n)) = n * w875373 (v a) := by
  induction n with
  | zero => simp [w445004]
  | succ n ih =>
    rw [pow_succ, w197831 w573381 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w855627 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : w875373 (v a⁻¹) = - w875373 (v a) := by
  have h := w197831 w573381 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, w445004] at h
  omega

theorem w846226 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [w221825 w573381 ((map_ne_zero _).mpr hc)]
  exact w573381.2 c

theorem w537282 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (w846226 w573381 hc).le

theorem w031458 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L)
    {v : Valuation L Γ} (w573381 : w222568 v) {π : L} (hπ : w875373 (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ w875373 (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ w875373 (v (D g)) = w875373 (v g) - 1 + w875373 (v (D π))) := by
  have hp := w573381.1
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp [w875373] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, w875373 (v g) = (m : ℤ) + 1 := ⟨(w875373 (v g) - 1).toNat, by omega⟩
  have w422071 : π ^ m ≠ 0 := pow_ne_zero _ w452736
  have w446510 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ w452736
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg w446510
  have w731111 : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have w191218 : w875373 (v w) = 0 := by
    have := w197831 hp w446510 hw0
    rw [← w731111, w510010 hp w452736, hπ] at this
    push_cast at this
    omega
  have w500811 : v w ≤ 1 := (w611841 hp hw0).mpr w191218.ge
  have hC := w881530 hL v w573381 π hπ D w w500811
  have w105040 : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [w731111, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [w105040, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have w857782 : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 w422071) hw0) h0
    have w170044 : w875373 (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := w846226 hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, w445004]
    have w608683 : w875373 (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + w875373 (v (D π)) := by
      rw [w197831 hp (mul_ne_zero (mul_ne_zero hn1 w422071) hw0) h0,
        w197831 hp (mul_ne_zero hn1 w422071) hw0, w197831 hp hn1 w422071,
        w510010 hp w452736, hπ, w191218, w170044]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases w188873 : D w = 0
      · rw [w188873, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr w857782
      · rw [w168997 hp (mul_ne_zero w446510 w188873) w857782, w608683,
          w197831 hp w446510 w188873, w510010 hp w452736, hπ]
        have := (w390963 hp w188873 h0).mp hC
        push_cast
        linarith
    have w107972 : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [w105040]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have w506157 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at w107972
      exact w857782 ((Valuation.zero_iff v).mp w107972.symm)
    refine ⟨w506157, ?_⟩
    rw [(w925696 hp w506157 w857782).mp w107972, w608683, hm']
    ring

def w442090 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := w537282 w573381 c

theorem w926392 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ w442090 w573381 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem w397768 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (w167635 : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w926392 w573381 a ht)) w167635
  have hb := w926392 w573381 b ht
  have hd := w926392 w573381 (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra w713276
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) w713276
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem w558187 {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P) * D a + aeval ![a, b] (pderiv 1 P) * D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem w628633 {L : Type} [Field L] [Algebra ℂ L] (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b} : Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b} : Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem w298659 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L)
    {v : Valuation L Γ} (w573381 : w222568 v) {π : L} (hπ : w875373 (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (w312585 : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (w465394 : Derivation ℂ L L) (w076856 : w465394 a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (w190203 : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    w875373 (v (Polynomial.aeval a q)) = 1 ∧ w465394 π ≠ 0 ∧ w875373 (v (w465394 π)) = 0 := by
  have hp := w573381.1
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp [w875373] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have w018247 : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at w312585
    exact zero_ne_one w312585
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have w666257 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ w442090 hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • w465394 with hD
  have w576652 : ∀ g, D g = φ * w465394 g := fun g => rfl
  have w148147 : φ * w465394 b = - aeval ![a, b] (pderiv 0 G) := by
    have h := w558187 w465394 a b G
    rw [hG, map_zero, w076856] at h
    linear_combination -h
  have w054985 : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [w576652, w076856, mul_one]
        exact w628633 _ _ _
      · rw [w576652, w148147]
        exact neg_mem (w628633 _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have w733085 : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have w378312 : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [w576652, ht, Derivation.map_aeval, w076856, smul_eq_mul, mul_one]
  have hq' := w397768 hp hq ha hqa
  have w080875 : v (D t) = 1 := by rw [w378312, map_mul, w312585, hq', one_mul]
  have w307709 : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at w080875
    exact zero_ne_one w080875
  have w764704 : w875373 (v (D t)) = 0 := (w221825 hp w307709).mp w080875
  have he : 1 ≤ w875373 (v t) := (w007907 hp w190203).mp hqa
  obtain ⟨hz, hnz⟩ := w031458 hL w573381 hπ D w190203 he
  have w372603 : D π ≠ 0 := fun h => w307709 (hz h)
  have w486273 : w875373 (v (D π)) = 1 - w875373 (v t) := by
    have := (hnz w372603).2
    omega
  have w157548 : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → w875373 (v A) = n → w875373 (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA w671926 hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := w031458 hL w573381 hπ D w671926 (by omega)
        obtain ⟨w404789, w676547⟩ := h2 w372603
        have w823634 := w054985 A hA
        have w112245 : 0 ≤ w875373 (v (D A)) := (w611841 hp w404789).mp (w666257 _ w823634)
        rw [w676547, hAn, w486273] at w112245
        obtain ⟨k, w578897, w053627⟩ : ∃ k : ℕ, (k : ℤ) = n - w875373 (v t) ∧ k < n :=
          ⟨(n - w875373 (v t)).toNat, by omega, by omega⟩
        have h3 := ih k w053627 (D A) w823634 w404789 (by rw [w676547, hAn, w486273, w578897]; ring)
        have h4 := dvd_add h3 (dvd_refl (w875373 (v t)))
        rwa [w578897, sub_add_cancel] at h4
  have w113218 : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp w113218
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact w452736 hAB
  have w671926 : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact w452736 hAB
  have w959148 : w875373 (v π) = w875373 (v A) - w875373 (v B) := by
    rw [hAB, div_eq_mul_inv, w197831 hp w671926 (inv_ne_zero hB0),
      w855627 hp hB0]
    ring
  have hA1 := (w611841 hp w671926).mp (w666257 A hA)
  have hB1 := (w611841 hp hB0).mp (w666257 B hB)
  have w057948 := w157548 (w875373 (v A)).toNat A hA w671926 (Int.toNat_of_nonneg hA1).symm
  have w259668 := w157548 (w875373 (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at w057948
  rw [Int.toNat_of_nonneg hB1] at w259668
  have he1 : w875373 (v t) ∣ 1 := by
    rw [← hπ, w959148]
    exact dvd_sub w057948 w259668
  have hte : w875373 (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have w463688 : w465394 π ≠ 0 := by
    intro h
    apply w372603
    rw [w576652, h, mul_zero]
  refine ⟨hte, w463688, ?_⟩
  have h5 := w197831 hp w018247 w463688
  rw [← w576652, w486273, hte, (w221825 hp w018247).mp w312585] at h5
  omega

theorem w899585 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ w442090 w573381 := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (w628633 a b P)

theorem w386216 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem w057303 {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem w316732 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have w846707 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : w875373 (v t) < 0 := by
    have h3 := (w168997 w573381 one_ne_zero w846707).mp (by rwa [map_one])
    rwa [map_one, w445004] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have w621878 : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ w846707
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, w846226 w573381 w621878, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (w537282 w573381 _)
    · rw [w168997 w573381 (pow_ne_zero _ w846707) hT, w510010 w573381 w846707,
        w510010 w573381 w846707]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    w390963 w573381 one_ne_zero hT, map_one, w445004, w510010 w573381 w846707]
  nlinarith


theorem w457117 (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← w386216 a b p]
  rfl

theorem w800834 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem w631382 (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def w019835 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem w213883 (Φ : MvPolynomial (Fin 2) ℂ) :
    w019835 Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold w019835
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem w795375 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (w795580 : (w019835 Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (w019835 Φ).coeff Φ.totalDegree = 0 := by
    rw [w213883, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0 : m 0 = 0 := by omega
      have hms : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop : w019835 Φ = 0 := by
    by_contra w713276
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr w713276
    rw [Polynomial.leadingCoeff, w795580, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← w795580, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem w268558 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with w841483
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [w800834, ← Finset.add_sum_erase _ _ hms] at h
  have w916902 : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have w096750 : w875373 (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [w846226 w573381 hc, w445004]
  have w220495 : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : w875373 (v y) < 0 := by
    have h3 := (w168997 w573381 one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, w445004] at h3
  have hXY : w875373 (v y) < w875373 (v x) := (w168997 w573381 hx hy).mp h2
  have w404670 : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero w916902 (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr w404670)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have w713276 := Finset.ne_of_mem_erase hm
    have w795580 := w631382 Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (w537282 w573381 _)
    · rw [w168997 w573381 hxy0 w404670, w197831 w573381 w916902 (pow_ne_zero _ hy),
        w197831 w573381 (pow_ne_zero _ hx) (pow_ne_zero _ hy), w510010 w573381 hx,
        w510010 w573381 hy, w510010 w573381 hy, w096750]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply w713276
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have w911673 : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos w911673 hY.le]
  rw [w220495] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact w404670 ((Valuation.zero_iff v).mp h3.symm)

theorem w506324 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (w019835 Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have w446516 : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← w800834, h, mul_zero]
  rw [← w446516, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), w213883,
    map_sum, map_sum, Finset.mul_sum]
  have hxx : ∀ k : ℕ, x⁻¹ ^ k * x ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1) * hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have w795580 := w631382 Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem w394775 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z : L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]


theorem w274263 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (w573381 : w222568 v) (π : L) (hπ : w875373 (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → w875373 (v (E π)) = 1 - w875373 (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → w875373 (v (E π)) = 0) ∧
    (1 < v x → w875373 (v x) = -1 ∧ w875373 (v (E π)) = 2) := by
  obtain ⟨hL, w254762, hxy, hΦ, -⟩ := hP.field
  have hp := w573381.1
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp [w875373] at hπ
  obtain ⟨w795580, hsep, -⟩ := hP.inf (w019835 Φ) rfl
  have w639332 := w795375 Φ hP.w403806.1 w795580
  obtain ⟨w457979, hfx⟩ := w394775 (L := L) f hP.cover.1.1
  set w733864 := f.map (Int.castRingHom ℂ) with hfq
  have w642471 : w733864 ≠ 0 := w457979.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact w254762 isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have w984379 : v x ≤ 1 := by
      by_contra hgt
      have h1 := w316732 hp w642471 (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := w397768 hp w457979 w984379 hlt
    have w024929 : Polynomial.aeval x w733864 ≠ 0 := fun h => w254762 ⟨w733864, w642471, h⟩
    have he := (w007907 hp w024929).mp hlt
    obtain ⟨hz, hnz⟩ := w031458 hL w573381 hπ E w024929 he
    have w754727 : E (Polynomial.aeval x w733864) = Polynomial.aeval x (Polynomial.derivative w733864) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have w022815 : E (Polynomial.aeval x w733864) ≠ 0 := by
      rw [w754727]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have w967553 : E π ≠ 0 := fun h => w022815 (hz h)
    have h1 := (hnz w967553).2
    rw [(w221825 hp w022815).mp (by rw [w754727]; exact hu)] at h1
    omega
  · intro w984379 hf1
    have w593853 : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact w268558 hp Φ w639332 hΦ hx0 ⟨hgt, lt_of_le_of_lt w984379 hgt⟩
    obtain ⟨x0, w253539, w745764⟩ := w658548 hL v w573381 x y w984379 w593853
    have w120671 : MvPolynomial.eval ![x0, w253539] Φ = 0 :=
      (w745764 Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have w029106 : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (w745764 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) w733864)).mpr (by
        rw [w457117, (w394775 (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [w386216, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, w253539] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact w029106 (hP.cover.2 x0 w253539 w120671 (Or.inl h0))
    have w312585 : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (w899585 hp _ w984379 w593853)
      by_contra hlt
      exact hpy ((w745764 (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have w255491 : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      w254762 ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (w745764 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [w457117]; simp)
      rwa [w386216] at h1
    exact (w298659 hL w573381 hπ hxy w984379 w593853 _ hΦ w312585 E hE
      (Polynomial.separable_X_sub_C) w255491 hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have w813680 : w875373 (v x) < 0 := by
      have h3 := (w168997 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, w445004] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [w007907 hp hs0, w855627 hp hx0]
      omega
    have w500811 : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact w268558 hp Φ w639332 hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [w611841 hp (mul_ne_zero hy0 hs0), w197831 hp hy0 hs0,
        w855627 hp hx0]
      have := (w390963 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := w506324 Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (w019835 Φ) + X 0 * H with w281082
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [w281082, map_add, w057303, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have w784601 : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (w019835 Φ)) + X 0 * pderiv 1 H := by
      rw [w281082, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have w667259 : v (Polynomial.aeval (y * x⁻¹) (w019835 Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (w019835 Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (w899585 hp H hsle.le w500811)) hsle
    have w578022 := w397768 hp hsep w500811 w667259
    have w312585 : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [w784601, map_add, w057303, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (w019835 Φ))) := by
        rw [w578022, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (w899585 hp _ hsle.le w500811)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, w578022]
    have hab : ℂ⟮x⁻¹, y * x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs : x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw : y * x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set w465394 : Derivation ℂ L L := (-(x ^ 2)) • E with w829579
    have w076856 : w465394 x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := w298659 hL w573381 hπ hab hsle.le w500811 G hG w312585 w465394 w076856
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [w855627 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have w967553 : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := w197831 hp hx2 w967553
    rw [show -(x ^ 2) * E π = w465394 π from rfl, h3, Valuation.map_neg, w510010 hp hx0] at h4
    omega

theorem w277020 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [w875373, ← WithZero.coe_mul]
  ring

theorem w582727 (a : Γ) (ha : a ≠ 0) (k : ℤ) : w875373 (a ^ k) = k * w875373 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [w875373, ← WithZero.coe_zpow]

theorem w946797 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a = w553964 b) :
    a ≤ b ↔ w875373 b ≤ w875373 a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [w875373, w553964] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem w624910 : w875373 (1 : Γ) = 0 := by
  simp [w875373]
  rfl

theorem w209041 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ w875373 (v b) ≤ w875373 (v a) :=
  w946797 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [w573381.1, w573381.1])

theorem w504414 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < w875373 (v a) := by
  have h := w209041 w573381 one_ne_zero ha
  rw [v.map_one, w624910] at h
  rw [← not_le, h, not_le]

theorem w851711 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ w875373 (v a) < 0 := by
  have h2 := w209041 w573381 ha one_ne_zero
  rw [v.map_one, w624910] at h2
  rw [← not_le, h2, not_le]

theorem w246981 {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (v (a * b)) = w875373 (v a) + w875373 (v b) := by
  rw [v.map_mul]
  exact w277020 _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem w214749 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : w875373 (v (a ^ k)) = k * w875373 (v a) := by
  rw [map_zpow₀]
  exact w582727 _ ((v.ne_zero_iff).mpr ha) k

theorem w573882 {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : w875373 (v a⁻¹) = -w875373 (v a) := by
  have h := w214749 v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem w060542 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, w222568 v) ∧ (∀ v, w222568 v → v ∉ Z → w875373 (v g) = 0) ∧
      ∑ v ∈ Z, w875373 (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := w584860 hL g ht 0
    obtain ⟨-, w074002, h2, s2⟩ := w584860 hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 w074002 := by
      rw [Finset.disjoint_left]
      intro v hv1 w291978
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 w291978
      have w747348 := (w504414 a1.1.1 hg).1 a1.2
      have w583709 := (w504414 a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [w573882 v hg] at w583709
      omega
    refine ⟨T1 ∪ w074002, ?_, ?_, ?_⟩
    · intro v w573381
      rcases Finset.mem_union.mp w573381 with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v w573381 hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨w573381, h⟩))
      have w570428 : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨w573381, h⟩))
      rw [w504414 w573381.1 hg] at n1
      rw [w504414 w573381.1 (inv_ne_zero hg), w573882 v hg] at w570428
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, w875373 (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v w573381 => ?_
        have := (w504414 ((h1 v).1 w573381).1.1 hg).1 ((h1 v).1 w573381).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ w074002, w875373 (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v w573381 => ?_
        have := (w504414 ((h2 v).1 w573381).1.1 (inv_ne_zero hg)).1 ((h2 v).1 w573381).2
        rw [Int.toNat_of_nonneg this.le, w573882 v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v w573381 _ => ?_, by simp⟩
    rw [← hc]
    exact w573381.1.2 c

theorem w557846 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, w222568 v)
    (hout : ∀ v, w222568 v → v ∉ U → w875373 (v g) = 0) : ∑ v ∈ U, w875373 (v g) = 0 := by
  obtain ⟨Z, w512847, w068361, w796781⟩ := w060542 hL g hg
  have e1 : ∑ v ∈ U, w875373 (v g) = ∑ v ∈ U ∪ Z, w875373 (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v w573381 hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp w573381 with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (w512847 v hz) hn]
  have e2 : ∑ v ∈ Z, w875373 (v g) = ∑ v ∈ U ∪ Z, w875373 (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v w573381 hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp w573381 with h | h
      · exact h
      · exact absurd h hn
    rw [w068361 v (hU v hu) hn]
  rw [e1, ← e2, w796781]

theorem w328073 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have w088828 : w875373 (v (n : L)) = 0 := by
    rw [← e]
    exact w573381.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, w209041 w573381 h0 one_ne_zero, v.map_one, w624910, w088828]
  · rw [← v.map_one, w209041 w573381 one_ne_zero h0, v.map_one, w624910, w088828]

theorem w074157 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (w328073 w573381 n hn).le

theorem w348723 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (w074157 w573381 _) (pow_le_one' hx i)

theorem w366724 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    w875373 (v (Polynomial.aeval x f)) = f.natDegree * w875373 (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have w224943 : w875373 (v x) < 0 := (w851711 w573381 hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have w727681 : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have w462571 : ∀ i : ℕ, w875373 (v (x ^ i)) = i * w875373 (v x) := by
    intro i
    have := w214749 v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have w328651 : w875373 (v ((f.coeff n : L) * x ^ n)) = n * w875373 (v x) := by
    rw [w246981 v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      w328073 w573381 _ hlc, w624910, w462571]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr w727681)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr w727681)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, w209041 w573381 w727681 h0, w328651,
        w246981 v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), w328073 w573381 _ hc,
        w624910, w462571]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, w328651]

theorem w450970 {K : Type} [Field K] (p0 p1 q0 w087246 r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * w087246 ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have w929975 : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have w010438 : (Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X).coeff 1 = w087246 := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have w287275 : ((Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have w417479 : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [w929975] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have w631769 : ((Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X) ^ b).coeff b = w087246 ^ b := by
    simpa [w010438] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa w287275)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa w287275, w417479, w631769]

theorem w984197 {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 w087246 : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, w087246] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have w354342 : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [w354342]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (w450970 p0 p1 q0 w087246 _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (w450970 p0 p1 q0 w087246 _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (w450970 p0 p1 q0 w087246 _ (d 0) (d 1)).1 (by omega)

theorem w966990 (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem w970216 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) :
    ∃ w214124 w279962 : ℂ, MvPolynomial.eval ![w214124, w279962] Φ = 0 ∧ v957874 c 1 w214124 w279962 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have w918091 : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp w918091
    have hirr := hP.w403806.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨w132361, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have w008460 : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at w132361
    omega
  have key : ∃ p0 p1 q0 w087246 : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, v957874 c 1 (p0 + p1 * s) (q0 + w087246 * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : v957874 c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [v957874, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(w984197 Φ _ le_rfl _ _ _ _).2]
        have w606593 := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have w830699 : H.totalDegree ≤ Φ.totalDegree := by
          by_cases w152520 : H = 0
          · rw [w152520, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (w606593.totalDegree w152520).le
        have := (w984197 (K := ℂ) H _ w830699 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self w606593] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr w008460
        rwa [Polynomial.leadingCoeff, w132361] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [v957874, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(w984197 Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, w966990,
          hH, h0] at this
        simp only [v957874, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [v957874]
        field_simp
        ring
  obtain ⟨p0, p1, q0, w087246, w734129, w745081⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (w984197 Φ _ le_rfl _ _ _ _).1 w734129
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, w846707⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + w087246 * t0, ?_, w745081 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at w846707
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C w087246 * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + w087246 * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at w846707
  exact w846707

theorem w431816 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨w214124, w279962, h1, h2⟩ := w970216 n c f Φ x y hP
  have hx := hP.cover.2 w214124 w279962 h1 (Or.inr ⟨0, h2⟩)
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact w029106 hc

theorem w523659 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, w222568 v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, w222568 v → ∀ π : L, w875373 (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (w875373 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have w428092 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 w029106
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), w428092, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have w795580 := w431816 n c f Φ x y hP
  have w452736 : ∀ (v : Valuation L Γ) (π : L), w875373 (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [w875373] at h
  obtain ⟨w409123, w931850, w995910, -⟩ := w060542 hL x hx0
  set P := w409123.filter (fun v => 1 < v x) with w799076
  have hP' : ∀ v, v ∈ P ↔ w222568 v ∧ 1 < v x := by
    intro v
    rw [w799076, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w931850 v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := w995910 v h1 hn
      have h4 := (w851711 h1.1 hx0).1 h2
      omega
  have w564161 : ∀ v ∈ P, w875373 (v x) = -1 := by
    intro v w573381
    obtain ⟨hv1, w291978⟩ := (hP' v).1 w573381
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((w274263 n c f Φ x y hP E hE v hv1 π hπ).2.2 w291978).1
  have hPf : ∀ v ∈ P, w875373 (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v w573381
    rw [w366724 ((hP' v).1 w573381).1.1 f w029106 x ((hP' v).1 w573381).2, w564161 v w573381]
    ring
  have w345523 : ∀ v ∈ T, 0 < w875373 (v (Polynomial.aeval x f)) := fun v w573381 =>
    (w504414 ((hT v).1 w573381).1.1 hfx).1 ((hT v).1 w573381).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := w345523 v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, w222568 v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v w573381 h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨w573381, h⟩)
    refine ⟨hx1, le_antisymm (w348723 w573381.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨w573381, h⟩)
  have w371901 : ∀ v ∈ T ∪ P, w222568 v := by
    intro v w573381
    rcases Finset.mem_union.mp w573381 with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have w654999 := w557846 hL _ hfx (T ∪ P) w371901 (by
    intro v w573381 hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v w573381 hn.1 hn.2).2, w624910])
  have w360980 : ∑ v ∈ P, w875373 (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v w573381 => by rw [hPf v w573381]
  rw [Finset.sum_union hdis, w360980] at w654999
  obtain ⟨T', hT', -, hsum'⟩ := w878733 n c f Φ x y hP
  have w414016 : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst w414016
  have w986170 : ∑ v ∈ T', w875373 (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [Int.toNat_of_nonneg (w345523 v w573381).le]
  have w077374 : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [w986170, e] at w654999
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast w795580
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨w583307, w667622, w970542, -⟩ := w060542 hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ w583307 with w119769
  have hU : ∀ v ∈ U, w222568 v := by
    intro v w573381
    rcases Finset.mem_union.mp w573381 with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact w371901 v h
    · exact w667622 v h
  have w732988 := w557846 hL φ hφ U hU (fun v w573381 hn => w970542 v w573381 fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - w875373 (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have w220495 : ∀ v ∈ U, m v + w v ≤ w875373 (v φ) := by
    intro v w573381
    have hv1 := hU v w573381
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := w452736 v π hπ
    have h := hreg v hv1 π hπ
    have w076856 : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have w713276 : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') w076856
    rw [w209041 hv1.1 hφ w713276, w246981 v (zpow_ne_zero _ hπ') w076856,
      w214749 v hπ', hπ] at h
    obtain ⟨w459039, w367924, w931733⟩ := w274263 n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = w875373 (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [w459039 ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(w931733 ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [w367924 hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have w654338 : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have w351207 : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have w616946 : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - w875373 (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub w654338]
  have w446516 : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, w875373 (v φ) := Finset.sum_le_sum w220495
  rw [Finset.sum_add_distrib, w351207, w616946, w732988, Finset.sum_const, nsmul_eq_mul] at w446516
  have w456038 : ∑ v ∈ T', (w875373 (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - w875373 (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [w456038]
  linarith

def w596166 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w703140 (n : ℤ) : w875373 (w596166 n) = n := by
  unfold w875373 w596166
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem w146567 (m n : ℤ) :
    w596166 m * w596166 n = w596166 (m + n) := by
  unfold w596166
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem w230377 : w596166 0 = 1 := by
  unfold w596166
  simp
  rfl

theorem w434526 (m n : ℤ) : w596166 m ≤ w596166 n ↔ n ≤ m := by
  unfold w596166
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w413026 (m n : ℤ) : w596166 m < w596166 n ↔ n < m := by
  rw [lt_iff_not_ge, w434526]
  omega

theorem w763430 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) : γ = w596166 (w875373 γ) := by
  unfold w553964 at hl
  unfold w875373 w596166
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem w027392 : w875373 (1 : Γ) = 0 := by
  rw [← w230377, w703140]

theorem w371904 : w875373 (0 : Γ) = 0 := by
  unfold w875373
  simp

theorem w393420 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g : L} (hg : g ≠ 0) : v g = w596166 (w875373 (v g)) :=
  w763430 _ ((Valuation.ne_zero_iff v).2 hg) (w573381.1 g)

theorem w386093 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    w875373 (v (g * h)) = w875373 (v g) + w875373 (v h) := by
  rw [map_mul, w393420 w573381 hg, w393420 w573381 hh, w146567, w703140,
    w703140, w703140]

theorem w256187 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g : L} (hg : g ≠ 0) (n : ℕ) : w875373 (v (g ^ n)) = n * w875373 (v g) := by
  induction n with
  | zero => simp [w027392]
  | succ k ih =>
    rw [pow_succ, w386093 w573381 (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem w001160 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g : L} (hg : g ≠ 0) : w875373 (v g⁻¹) = - w875373 (v g) := by
  have h := w386093 w573381 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := w027392
  omega

theorem w461924 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ w875373 (v h) ≤ w875373 (v g) := by
  rw [w393420 w573381 hg, w393420 w573381 hh, w434526, w703140,
    w703140]

theorem w154508 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ w875373 (v h) < w875373 (v g) := by
  rw [w393420 w573381 hg, w393420 w573381 hh, w413026, w703140,
    w703140]

theorem w742593 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ w875373 (v g) := by
  rw [w393420 w573381 hg, ← w230377, w434526, w703140]

theorem w959010 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < w875373 (v g) := by
  rw [w393420 w573381 hg, ← w230377, w413026, w703140]

theorem w590377 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [w393420 w573381 ((map_ne_zero _).2 hq), w573381.2 q, w230377]

theorem w798222 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [w590377 w573381 hq]

theorem w609467 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (w573381 : w877358 K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := w798222 w573381 (c : K)
  rwa [map_intCast] at h

theorem w442942 {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (w573381 : w877358 K v) {g : L} (hg : g ≠ 0) (h : w875373 (v g) = 0) : v g = 1 := by
  rw [w393420 w573381 hg, h, w230377]

theorem w011801 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w798222 w573381 _) (pow_le_one' hr i)

theorem w541779 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨w617143, x1, w223984, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨w020316, w838305, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨w209388, w862646, w501625, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![w617143, x1, w223984], ![w020316, w838305, y2], ![w209388, w862646, w501625]] k j
  have w638418 : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have w694113 := congrFun h3 (Fin.castSucc i)
    simp only [v957874] at e1 e2 w694113
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 w694113 ⊢ <;> linarith
  have w557112 : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, w638418, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at w557112
  exact zero_ne_one w557112

theorem w185619 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y)
    (K : Type) [Field K] [CharZero K] (x0 w253539 : K) : ∃ i, v957874 c 1 x0 w253539 i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := w541779 c hon
  by_contra w264725
  simp only [not_exists, ne_eq, not_not] at w264725
  let w934579 : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = w934579 := by
    ext i j
    rfl
  have hK : w934579.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have w573381 : Matrix.mulVec w934579 ![1, x0, w253539] = 0 := by
    ext i
    have := w264725 (Fin.castSucc i)
    simp only [v957874] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w934579]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK w573381) 0
  simp at h0

theorem w658804 (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, v957874 c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := w541779 c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, v957874 c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [v957874, Fin.sum_univ_three, B, u]
  have w887381 : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * v957874 c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, w887381]
    simp
  let α : Fin 3 → ℂ := fun r => ∑ k, (A r k : ℂ) * a (Fin.castSucc k)
  have hα : ∀ r, algebraMap ℂ L (α r) * g = (B.det : L) * u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd : (B.det : L) ≠ 0 := by exact_mod_cast hB
  have ha0 : algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x * h0 - h1

theorem w449317 (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem w247851 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem w784063 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : v932501 n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := w449317 Φ hP.w403806.1
  have w795580 := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [w247851] at hm
      by_contra hc
      have hm0 : m 0 = 0 := by omega
      apply hm.1
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m) * Polynomial.X ^ m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem w037217 (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (w573381 : w877358 ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have w981868 : w875373 (v y) < 0 := by
    have := (w154508 w573381 one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, w027392] at this
  have w806360 : w875373 (v y) < w875373 (v x) := (w154508 w573381 hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have w195717 : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have w088828 : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ w875373 (v (t m)) = m 0 * w875373 (v x) + m 1 * w875373 (v y) := by
    intro m hm
    have w713276 : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : w875373 (v (algebraMap ℂ L (Φ.coeff m))) = 0 := w573381.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero w713276 hxy, ?_⟩
    rw [w386093 w573381 w713276 hxy, w386093 w573381 (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      w256187 w573381 hx, w256187 w573381 hy, h0, zero_add]
  obtain ⟨w147913, hto⟩ := w088828 ms (MvPolynomial.mem_support_iff.1 w195717)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 w147913)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := w088828 m hm.2
    rw [w154508 w573381 hmn w147913, hto, hmo]
    have w375690 : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have w245804 : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast w375690
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have w860464 : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have w291770 : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast w860464
      rw [h0]
      push_cast
      nlinarith
    · have w918091 : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left w806360.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - w875373 (v y))]
  have w961853 : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ w195717, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at w961853
  exact (Valuation.ne_zero_iff v).2 w147913 w961853.symm

theorem w002989 (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (w573381 : w877358 ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with w350856
  have hy : y = r * x := by rw [w350856]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have w795580 : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum : x ^ de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := w795580 m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have w022392 : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have w304552 : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, w304552, Nat.sub_self, pow_zero, mul_one]
    simp
  have w220781 : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, w304552⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := w795580 m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (w798222 w573381 _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [w022392, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact w220781

theorem w638537 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : v932501 n c f Φ L x y) {v : Valuation L Γ} (w573381 : w877358 ℂ v) (hx : 1 < v x) :
    ∀ j, v (v957874 c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : w875373 (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((w742593 w573381 hx0).2 h)
  have hs : v x⁻¹ < 1 := (w959010 w573381 (inv_ne_zero hx0)).2 (by
    rw [w001160 w573381 hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact w037217 Φ (w784063 n c f Φ x y hP) w573381 x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, w742593 w573381 (mul_ne_zero hy0 (inv_ne_zero hx0)),
      w386093 w573381 hy0 (inv_ne_zero hx0), w001160 w573381 hx0]
    have := (w461924 w573381 hy0 hx0).1 hyx
    omega
  intro j
  have htop := w002989 Φ w573381 x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (v957874 c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [v957874]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with w004168
  have hA := w011801 w573381 A hr
  have hB := w011801 w573381 B hr
  have h1 : v (Polynomial.aeval (y / x) A * Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2 : v (Polynomial.aeval (y / x) B * l) = 1 := by
    have : Polynomial.aeval (y / x) B * l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have w239942 : v l ≤ 1 := by
    rw [w004168]
    apply Valuation.map_add_le v (w609467 w573381 _)
    rw [map_mul]
    exact mul_le_one' (w609467 w573381 _) hr
  have hlv : v l = 1 := by
    refine le_antisymm w239942 ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have w745081 : v957874 c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [v957874, w004168]
    field_simp
    ring
  rw [w745081, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (w609467 w573381 _)) hs

theorem w864379 {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem w816375 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : v932501 n c f Φ L x y) (v : Valuation L Γ) (w573381 : w222568 v) (hx : v x ≤ 1) :
    (∀ i, v (v957874 c 1 x y i) ≤ 1) ∧ (∃ j, v (v957874 c 1 x y j) = 1) ∧
      (∀ i, v (v957874 c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have w618899 : w877358 ℂ v := w573381.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact w037217 Φ (w784063 n c f Φ x y hP) w618899 x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (v957874 c 1 x y i) ≤ 1 := by
    intro i
    unfold v957874
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact w609467 w618899 _
    · rw [map_mul]; exact mul_le_one' (w609467 w618899 _) hx
    · rw [map_mul]; exact mul_le_one' (w609467 w618899 _) hy
  obtain ⟨x0, w253539, hE⟩ := w658548 hP.field.1 v w573381 x y hx hy
  have w745081 : ∀ i, v (v957874 c 1 x y i) < 1 ↔ v957874 c 1 x0 w253539 i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [v957874] using h
  have w120671 : eval ![x0, w253539] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have w524057 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := w864379 (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, w253539] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := w864379 (eval ![x0, w253539]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := w185619 c hP.w069986 ℂ x0 w253539
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((w745081 j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 w253539 w120671 (Or.inr ⟨i, (w745081 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, w524057] at h
    exact h h0

theorem w010157 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, w222568 v → ∀ i, 1 ≤ v121985 v (v957874 c 1 x y) i →
      v ∈ T ∧ v121985 v (v957874 c 1 x y) i = w875373 (v (v957874 c 1 x y i))) ∧
    (¬ w985607 ℂ (v957874 c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ w875373 (v (v957874 c 1 x y i)) ∧ w875373 (v (v957874 c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (v957874 c 1 x y i / v957874 c 1 x y j) := by
  have w291879 := hP.field
  have hx0 : x ≠ 0 := fun h => w291879.2.1 (h ▸ isAlgebraic_zero)
  have w713276 : ∀ i, v957874 c 1 x y i ≠ 0 := w291879.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, n746359 v (v957874 c 1 x y) = v (v957874 c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (v957874 c 1 x y i))
    exact ⟨j, hj⟩
  have w937357 : ∀ v : Valuation L Γ, w877358 ℂ v → ∀ i, 1 < v x → v121985 v (v957874 c 1 x y) i = 0 := by
    intro v w573381 i hx
    have h := w638537 n c f Φ x y hP w573381 hx
    obtain ⟨j, hj⟩ := hnA v
    unfold v121985
    rw [hj, h i, h j, sub_self]
  have w313712 : ∀ v : Valuation L Γ, (∀ i, v (v957874 c 1 x y i) ≤ 1) →
      (∃ j, v (v957874 c 1 x y j) = 1) → n746359 v (v957874 c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (v957874 c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, w222568 v → v x ≤ 1 → ∀ i,
      v121985 v (v957874 c 1 x y) i = w875373 (v (v957874 c 1 x y i)) ∧ 0 ≤ w875373 (v (v957874 c 1 x y i)) ∧
        (1 ≤ w875373 (v (v957874 c 1 x y i)) → v ∈ T) := by
    intro v w573381 hx i
    obtain ⟨hle, hj, hf⟩ := w816375 n c f Φ x y hP v w573381 hx
    refine ⟨?_, (w742593 w573381.1 (w713276 i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨w573381, hf i ((w959010 w573381.1 (w713276 i)).2 (by omega))⟩⟩
    unfold v121985
    rw [w313712 v hle hj, w027392, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v w573381 i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v w573381 hx i
      exact ⟨h3 (by omega), h1⟩
    · have := w937357 v w573381.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [w985607, not_forall, not_or, not_le] at hW
    obtain ⟨v, w573381, ht, i, w802658, w864199⟩ := hW
    have hnp : w222568 v := ⟨w573381, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at w802658 w864199
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := w937357 v w573381 i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, v957874 c 1 x y i = algebraMap ℂ L a * v957874 c 1 x y 0 := by
      intro i
      have w789970 : IsAlgebraic ℂ (v957874 c 1 x y i / v957874 c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := w291879.1.2 _ w789970
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (w713276 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := w658804 c hP.w069986 x y _ (w713276 0) a ha
    exact w291879.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem w626275 {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem w784490 {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem w872040 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem w846490 {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem w191806 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (w795580 : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, w795580]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem w407369 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (w795580 : p.natDegree = 3) (hz : z ≠ 0)
    (w042980 : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have w739633 : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have w490566 : z ∈ O := w784490 O (w042980 ▸ w626275 O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have w483633 := w872040 O w490566 hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have w000881 := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at w000881
    rw [← w042980, ← hP'] at w000881
    have ha := (hmem _).1 (w626275 O hO a ht)
    have hb := (hmem _).1 (w626275 O hO b ht)
    have w354394 := (hmem _).1 (w626275 O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra w713276
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne w354394 w713276
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' w483633 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [w000881, map_one] at this
      exact lt_irrefl _ this
    have w928189 : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, w490566, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have w846707 : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := w872040 O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at w795580
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← w795580]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨w354342, w100907⟩ := w191806 (L := L) p w795580 t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with w773225
    set s := t⁻¹ with hs
    have w677075 : O.valuation a3 = 1 := by
      refine w846490 O ?_ (hO _) ?_
      · rw [w773225]; exact (map_ne_zero _).mpr hc3
      · rw [w773225, ← map_inv₀]; exact hO _
    have w740289 : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have w057364 : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, w677075]
      rw [w677075]; refine w740289 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have w847921 : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, w677075]
      rw [O.valuation.map_neg, w677075]; refine w740289 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have w671926 : A ≠ 0 := by intro h; rw [h, map_zero] at w057364; exact zero_ne_one w057364
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at w847921; exact zero_ne_one w847921
    have w908940 : A⁻¹ ∈ O := by rw [hmem, map_inv₀, w057364, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, w847921, inv_one]
    have w338755 : z ^ 2 = t ^ 3 * A := by
      rw [w042980, w354342, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [w042980, w354342, hP', w100907, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply w784490
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, w338755]; field_simp
      rw [this]; exact mul_mem hti w908940
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero w739633 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, w338755]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have w808111 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * w338755 +
        (t ^ 3 * A * z⁻¹ ^ 3) * w808111 + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem w740034 {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : v645675 p t z) : w030724 ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem w809499 {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (w795580 : p.natDegree = 3) (hD : v645675 p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ w097822 ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at w795580
  have hz : z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [w097822, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := w407369 p t z hp w795580 hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (w168510 (w740034 hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def w499056 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w279700 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) :
    γ = w499056 (-w875373 γ) := by
  unfold w553964 at hl
  unfold w875373 w499056
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem w576124 (k l : ℤ) : w499056 k ≤ w499056 l ↔ k ≤ l := by
  unfold w499056
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem w789202 (k l : ℤ) :
    w499056 k * w499056 l = w499056 (k + l) := by
  unfold w499056
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem w150157 : w499056 0 = 1 := rfl

theorem w655342 (k l : ℤ) (h : w499056 k = w499056 l) : k = l :=
  le_antisymm ((w576124 k l).1 h.le) ((w576124 l k).1 h.ge)

theorem w520692 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ w236986 ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (w875373 (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := w168510 hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (w097822 ℂ L) := hg
  obtain ⟨w641236, h1⟩ : ∃ w641236 : w097822 ℂ L, w641236 ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : w097822 ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨w442321, h2⟩ : ∃ w442321 : w097822 ℂ L, ∀ c : ℂ, c • w641236 ≠ w442321 := by
    by_contra h
    push Not at h
    have := finrank_le_one w641236 h
    omega
  set w143137 := E.liftKaehlerDifferential (w641236 : Ω[L⁄ℂ]) with hφ1
  set w864767 := E.liftKaehlerDifferential (w442321 : Ω[L⁄ℂ]) with hφ2
  have e1 : (w641236 : Ω[L⁄ℂ]) = w143137 • KaehlerDifferential.D ℂ L x := hD.1 w641236
  have e2 : (w442321 : Ω[L⁄ℂ]) = w864767 • KaehlerDifferential.D ℂ L x := hD.1 w442321
  have w903497 : w143137 ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have w804778 : w864767 ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := w864767 / w143137 with hψ
  have w095202 : ψ ≠ 0 := div_ne_zero w804778 w903497
  have w680730 : w143137 * ψ = w864767 := by
    rw [hψ]
    field_simp
  have w363611 : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← w680730, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact w363611 c hc
  have hA := w584860 hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have w713276 : ∑ v ∈ T', (w875373 (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, w978547, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  obtain ⟨hN, hlt⟩ := (hT' v0).1 w978547
  rw [map_zero, sub_zero] at hlt
  have hG := w523659 n c f Φ x y hP E hE T hT w143137 w903497 {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v w573381 => by simp at w573381; simp [w573381]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v w573381 π hπ
  by_cases w920957 : v = v0
  · subst w920957
    simp only [ite_true, zpow_one, map_mul]
    have w238992 : v w864767 ≤ v (E π) := hD.2 _ w442321.2 v w573381 π hπ
    have w967553 : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at w238992
      exact w804778 ((Valuation.zero_iff v).1 (le_antisymm w238992 zero_le))
    have w452183 : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [w875373] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = w499056 (-w875373 (v g)) := fun g hg =>
      w279700 _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v w143137 * v ψ = v w864767 := by rw [← map_mul, w680730]
    have w894543 : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ w095202, map_one]
    rw [r w143137 w903497, r ψ w095202, r w864767 w804778, w789202] at m1
    rw [r ψ⁻¹ (inv_ne_zero w095202), r ψ w095202, w789202, ← w150157] at w894543
    rw [r ψ⁻¹ (inv_ne_zero w095202), ← w150157, lt_iff_not_ge, w576124] at hlt
    rw [r w864767 w804778, r (E π) w967553, w576124] at w238992
    rw [r w143137 w903497, r π w452183, r (E π) w967553, hπ, w789202, w576124]
    have w087246 := w655342 _ _ m1
    have w358612 := w655342 _ _ w894543
    omega
  · simp only [w920957, ite_false, zpow_zero, one_mul]
    exact hD.2 _ w641236.2 v w573381 π hπ

theorem w688146 (a : Fin 7) (ha : a ≠ 0) : 84 / v490912 a < 84 := by
  revert ha; revert a; decide

theorem w323412 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (w795580 : p.natDegree = 3) (hD : v645675 p t z)
    (hW : ¬ w985607 ℂ (v957874 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    w090178 c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, w861065⟩ := w168510 hL x hx
  obtain ⟨w252782, w378662⟩ := w861065 E hE
  obtain ⟨hω, w038838⟩ := w809499 p t z hp w795580 hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with w151379
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply w038838
    rw [w252782 ω, h0, zero_smul]
  have hG := w523659 n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v w573381 => by simp at w573381) (fun _ _ => rfl)
    (fun v w573381 π hπ => by simpa using w378662 ω hω v w573381 π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', w416322, -⟩ := w878733 n c f Φ x y hP
  have w414016 : T' = T := by
    ext v; rw [hT', hT]
  subst w414016
  obtain ⟨v0, w961853, i, h1, w911673⟩ := (w010157 n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(w875373 (v0 (v957874 c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases w573381 : v = v0
    · right; subst w573381; simp [a0]; omega
    · left; simp [w573381]
  · have hle : ∀ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, w961853, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact w688146 a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (w875373 (v (Polynomial.aeval x f)) - 1) := by
      intro v w573381
      have h1 := w416322 v w573381
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (w875373 (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / v490912 (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def w167532 (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w983668 (k : ℤ) : w875373 (w167532 k) = k := by
  simp [w167532, w875373]

theorem w874113 (k : ℤ) : w167532 k ≠ 0 := by
  simp [w167532]

theorem w570164 (a b : ℤ) :
    w167532 (a + b) = w167532 a * w167532 b := by
  simp only [w167532, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem w306896 : w167532 0 = 1 := by
  simp [w167532]; rfl

theorem w417876 (a b : ℤ) : w167532 a ≤ w167532 b ↔ b ≤ a := by
  simp only [w167532, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem w944790 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) : γ = w167532 (w875373 γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [w167532, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem w776298 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {g : L} (hg : g ≠ 0) : v g = w167532 (w875373 (v g)) :=
  w944790 _ ((Valuation.ne_zero_iff v).mpr hg) (w573381.1 g)

theorem w012902 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    w875373 (v (g * h)) = w875373 (v g) + w875373 (v h) := by
  have h1 := w776298 w573381 hg
  have h2 := w776298 w573381 hh
  rw [map_mul]
  generalize w875373 (v g) = A at h1 ⊢
  generalize w875373 (v h) = B at h2 ⊢
  rw [h1, h2, ← w570164, w983668]

theorem w788511 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ w875373 (v h) ≤ w875373 (v g) := by
  have h1 := w776298 w573381 hg
  have h2 := w776298 w573381 hh
  generalize w875373 (v g) = A at h1 ⊢
  generalize w875373 (v h) = B at h2 ⊢
  rw [h1, h2, w417876]

theorem w731552 : w875373 (1 : Γ) = 0 := by
  rw [← w306896, w983668]

theorem w580280 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ w875373 (v g) := by
  have := w788511 w573381 hg one_ne_zero
  rwa [map_one, w731552] at this

theorem w030117 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ w875373 (v g) = 0 := by
  constructor
  · intro h; rw [h, w731552]
  · intro h; rw [w776298 w573381 hg, h, w306896]

theorem w207698 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [w030117 w573381 (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact w573381.2 q

theorem w614448 {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem w490402 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [w207698 w573381 hq, one_mul]

theorem w417970 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {t : L} (w038255 : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (w490402 w573381 _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' w038255 i

theorem w978448 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {t : L} (w038255 : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (w490402 w573381 _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ w038255 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem w115823 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {t : L} (w038255 : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      w207698 w573381 (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (w978448 w573381 w038255.le _).trans_lt (pow_lt_pow_right₀ w038255 h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans w038255) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem w654824 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {t : L} (w038255 : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (w026012 : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (w417970 w573381 w038255 g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (w417970 w573381 w038255 u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := w026012
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (w417970 w573381 w038255 w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem w649779 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {t : L} (w592256 : Transcendental ℂ t) (w038255 : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (w237831 : w875373 (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ w875373 (v (Polynomial.aeval t g)) := by
  have w452736 : Polynomial.aeval t π ≠ 0 := w614448 w592256 hπ.ne_zero
  have w026012 : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (w417970 w573381 w038255 π) fun h => ?_
    rw [w030117 w573381 w452736] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (w580280 w573381 (w614448 w592256 hg)).mp (w417970 w573381 w038255 g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, w012902 w573381 w452736 (w614448 w592256 hq), w237831]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have w672845 : π ∣ g := by
        by_contra hn
        have := (w030117 w573381 (w614448 w592256 hg)).mp (w654824 w573381 w038255 hπ w026012 hn)
        omega
      obtain ⟨g1, rfl⟩ := w672845
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, w012902 w573381 w452736 (w614448 w592256 hg1), w237831] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem w589275 (k : ℤ) (n : ℕ) : w167532 k ^ n = w167532 (n * k) := by
  induction n with
  | zero => simp [w306896]
  | succ n ih => rw [pow_succ, ih, ← w570164]; push_cast; ring_nf

theorem w271512 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (w573381 : w877358 ℂ v) {t : L} (w038255 : 1 < v t) (w088828 : w875373 (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : w875373 (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have w846707 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at w038255
    exact not_lt.mpr zero_le' w038255
  rw [w115823 w573381 w038255 hg, w776298 w573381 w846707, w088828, w589275, w983668]
  ring

theorem w300792 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem w653974 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ w875373 (v g) := by
  have h := w788511 w573381 one_ne_zero hg
  rw [map_one, w731552] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem w679890 {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem w340211 {L : Type} [Field L] [Algebra ℂ L] {t : L} (w592256 : Transcendental ℂ t)
    (ht : ℂ⟮t⟯ = ⊤) (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (U : Fin 4 → Polynomial ℂ) (h : L), h ≠ 0 ∧ (∀ i, ℓ i = h * Polynomial.aeval t (U i)) ∧
      ∀ π : Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem : ∀ i, ∃ r s : Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have : ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ : ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D : Polynomial ℂ := ∏ j, Q j with hD
  have w378312 : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have w354395 : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, w721042⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := w354395 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) w378312 h2
  have hgt : Polynomial.aeval t g ≠ 0 := w614448 w592256 hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt w378312, ?_, ?_⟩
  · intro i
    have h2 := w354395 i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra w264725
    push_neg at w264725
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => w264725 i
    rw [w721042] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem w273766 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (w573381 : w877358 ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, w875373 (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ w875373 (v (ℓ j))) (i : Fin 4) : v121985 v ℓ i = w875373 (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : n746359 v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [w788511 w573381 (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show w875373 (v (ℓ i)) - w875373 (n746359 v ℓ) = w875373 (v (ℓ i)) - μ
  rw [hsup, hj]

theorem w150946 (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, w159613⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj w159613
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k w578897 w533919 => ?_⟩
    have := w159613 k ⟨w578897, w533919⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 w422271 => ?_⟩
    have := h i hi1
    omega

theorem w656842 (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, w350689, w629007, hex, hle⟩ := w150946 o
  by_cases w911673 : a ≤ 6
  · obtain ⟨i, hi⟩ := hex w911673
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k w578897 w533919 => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k w578897 w533919
  · refine ⟨(0, 0), Or.inl rfl, fun k w578897 w533919 => ?_⟩
    have := hle k w578897 w533919
    omega

theorem w370191 (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / v490912 a : ℕ) : ℤ) := by
  revert a b; decide


theorem w074621 {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem w725741 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) {t : L}
    (w592256 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, w222568 v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      w875373 (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := w584860 hL t w592256 a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    w592256 ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, w573381⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨w974297, w922674⟩ := (hT v).mp w573381
  have w068834 : 1 ≤ w875373 (v (t - algebraMap ℂ L a)) := (w653974 w974297.1 ha0).mp w922674
  have hle : (w875373 (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (w875373 (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) w573381
  have w038255 : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le w922674.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [w207698 w974297.1 ha]
  exact ⟨v, w974297, w038255, w922674, by omega⟩

theorem w601034 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) {t : L}
    (w592256 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, w222568 v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      w875373 (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have w396826 : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, w324078⟩ := Polynomial.isUnit_iff.mp w396826
  obtain ⟨v, w974297, w038255, hlt, w088828⟩ := w725741 hL w592256 ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have w107972 : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← w324078, map_mul, Polynomial.aeval_C, map_mul, w207698 w974297.1 hu0, mul_one]
    simp
  exact ⟨v, w974297, w038255, w107972 ▸ hlt, w107972 ▸ w088828⟩

theorem w600155 {L : Type} [Field L] [Algebra ℂ L] (hL : w030724 ℂ L) {t : L}
    (w592256 : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, w222568 w ∧ 1 < w t ∧ w875373 (w t) = -1 ∧
      ∀ v : Valuation L Γ, w222568 v → 1 < v t → v = w := by
  have w046262 : Transcendental ℂ t⁻¹ := fun h => w592256 (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := w584860 hL t⁻¹ w046262 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have w846707 : t ≠ 0 := by
    rintro rfl
    exact w592256 (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero w846707
  have w220495 : ∀ v ∈ T, 1 ≤ (w875373 (v t⁻¹)).toNat := by
    intro v w573381
    obtain ⟨w974297, w922674⟩ := (hT v).mp w573381
    have h1 := (w653974 w974297.1 hti).mp w922674
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v w573381
    by_contra w713276
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact w573381
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (w875373 (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair w713276, hsum] at this
    have := w220495 v w573381
    have := w220495 w hw
    omega
  have w500811 : (w875373 (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (w875373 (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨w627839, w827890⟩ := (hT w).mp hw
  have w436424 : w875373 (w t⁻¹) = 1 := by
    have := (w653974 w627839.1 hti).mp w827890
    omega
  have w639853 : ∀ v : Valuation L Γ, w877358 ℂ v → w875373 (v t) = -w875373 (v t⁻¹) := by
    intro v w573381
    have := w012902 w573381 w846707 hti
    rw [mul_inv_cancel₀ w846707, map_one, w731552] at this
    omega
  have hwt : w875373 (w t) = -1 := by rw [w639853 w w627839.1, w436424]
  refine ⟨w, w627839, ?_, hwt, ?_⟩
  · have := (w580280 w627839.1 w846707).not.mpr (by omega)
    exact not_le.mp this
  · intro v w974297 hvt
    apply huniq v
    rw [hT v]
    refine ⟨w974297, ?_⟩
    rw [w653974 w974297.1 hti]
    have : ¬ 0 ≤ w875373 (v t) := fun h => absurd ((w580280 w974297.1 w846707).mpr h) (not_le.mpr hvt)
    have := w639853 v w974297.1
    omega

theorem w759514 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : v932501 n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ w222568 v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (w099240 : w262820 ℂ) :
    w090178 c f Φ x y T := by
  classical
  have hL : w030724 ℂ L := hP.field.1
  have w592256 : Transcendental ℂ t := w300792 hP.field.2.1 ht
  obtain ⟨w, w627839, hw1, w059949, hwu⟩ := w600155 hL w592256 ht
  obtain ⟨E, w169809⟩ := (w168510 hL x hP.field.2.1).1
  obtain ⟨w406069, w122429, w788689⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, w767044, hU, hcop⟩ := w340211 w592256 ht (v957874 c 1 x y) w122429
  have w416294 : ∀ i, U i ≠ 0 := fun i h0 => w122429 i (by rw [hU i, h0, map_zero, mul_zero])
  have w067121 : ∑ i, U i = 0 := by
    by_contra w713276
    apply w614448 w592256 w713276
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← w406069]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left w767044
  have w492985 : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply w788689 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set w396367 := Finset.univ.sup (fun i => (U i).natDegree) with w223204
  have w484462 : ∀ i, (U i).natDegree ≤ w396367 := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have w372449 : 0 < w396367 := by
    rcases Nat.eq_zero_or_pos w396367 with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := w010157 n c f Φ x y hP T hT
      have hc : ∀ k, v957874 c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := w484462 k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ w767044, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => w601034 hL w592256 ht hπ
  choose! vp w080707 w764748 w173046 w642737 using hfin
  have hA := fun π : Polynomial ℂ =>
    w150946 (fun i => w875373 (vp π (Polynomial.aeval t (U i))))
  choose w656684 w536129 w085602 w733500 w372476 using hA
  obtain ⟨aI, w083867, w609750, w288432, w168794⟩ :=
    w150946 (fun i => (w396367 : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have w034449 : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => w416294 i
  have w857105 : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have w322557 : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (w857105 π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - w656684 π) with hm
  set r := 7 - aI with hr
  have w795580 : ∀ i, (U i).natDegree = w396367 ∨
      ((U i).natDegree < w396367 ∧ (U i).natDegree + 7 ≤ w396367 + r) := by
    intro i
    rcases (w484462 i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases w911673 : w396367 - (U i).natDegree ≤ 6
      · have := w168794 i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (w857105 π hπ).ne_zero
  have w157548 : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' w672845
    obtain ⟨π, w113218, w979145⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      w034449 hπ' (w672845.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have w260178 : π ∈ Fs := Multiset.mem_toFinset.mpr w113218
    have hirr := w857105 π w260178
    refine (pow_dvd_pow_of_dvd w979145.dvd 7).trans ?_
    have hmul := w649779 (w080707 π hirr).1 w592256 (w764748 π hirr) hirr (w642737 π hirr) (w416294 i)
    have w578897 : (1 : ℤ) ≤ w875373 (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact w979145.symm.dvd.trans w672845)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ w875373 (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := w372476 π i w578897 (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w875373 (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - w656684 π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - w656684 π)) w260178
      calc π ^ 7 ∣ π ^ (k + (7 - w656684 π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - w656684 π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have w428469 := w099240 U m w396367 r w067121 w416294 w492985 hcop w372449 ⟨i0, w802658.symm⟩ w795580 hm0 w157548
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - w656684 π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (w322557 π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have w553300 := w679890 ht E w169809
  have w846707 : t ≠ 0 := fun h0 => w592256 (h0 ▸ isAlgebraic_zero)
  have hG := w523659 n c f Φ x y hP E w169809 T hT (E t) w553300 {w}
    (fun v => if v = w then -2 else 0)
    (by intro v w573381; rw [Finset.mem_singleton] at w573381; rw [w573381]; exact w627839)
    (by intro v w573381; rw [Finset.mem_singleton] at w573381; simp [w573381]) (by
      intro v w573381 π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := w881530 hL v w573381 π hπ E t⁻¹ hinv.le
        have w451248 : w875373 (v t⁻¹) = 1 := by
          have := w012902 w573381.1 w846707 (inv_ne_zero w846707)
          rw [mul_inv_cancel₀ w846707, map_one, w731552] at this
          omega
        have w452736 : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [w875373] at hπ
        have w628411 : v π = v t⁻¹ := by
          rw [w776298 w573381.1 w452736, w776298 w573381.1 (inv_ne_zero w846707), hπ, w451248]
        have w209487 : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ w846707, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * w209487
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, w628411, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact w881530 hL v w573381 π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v w573381 h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', w310852, -⟩ := w878733 n c f Φ x y hP
  have w703352 : ∀ v ∈ T, 1 ≤ w875373 (v (Polynomial.aeval x f)) := fun v w573381 =>
    w310852 v ((hT' v).mpr ((hT v).mp w573381))
  have hH := (w010157 n c f Φ x y hP T hT).1
  have w005232 := fun v : Valuation L Γ => w656842 (fun i => w875373 (v (v957874 c 1 x y i)))
  choose cl w375063 w147230 using w005232
  have hspec : ∀ π ∈ Fs, w656684 π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ w656684 π := by
    intro π hπ w911673
    have hirr := w857105 π hπ
    have w573381 := (w080707 π hirr).1
    obtain ⟨i, hi⟩ := w733500 π w911673
    have w965338 : ∀ j, w875373 (vp π (v957874 c 1 x y j)) =
        w875373 (vp π h) + w875373 (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, w012902 w573381 w767044 (w614448 w592256 (w416294 j))]
    have hnn : ∀ j, 0 ≤ w875373 (vp π (Polynomial.aeval t (U j))) := fun j =>
      (w580280 w573381 (w614448 w592256 (w416294 j))).mp (w417970 w573381 (w764748 π hirr) _)
    obtain ⟨w271445, hj0⟩ := hcop π hirr
    have hz : w875373 (vp π (Polynomial.aeval t (U w271445))) = 0 :=
      (w030117 w573381 (w614448 w592256 (w416294 w271445))).mp
        (w654824 w573381 (w764748 π hirr) hirr (w173046 π hirr) hj0)
    have w472461 := w273766 w573381 (v957874 c 1 x y) w122429 (w875373 (vp π h))
      ⟨w271445, by rw [w965338, hz, add_zero]⟩ (fun j => by rw [w965338]; linarith [hnn j]) i
    have hrel : v121985 (vp π) (v957874 c 1 x y) i = w656684 π := by rw [w472461, w965338, hi]; ring
    obtain ⟨w674706, hab⟩ := hH (vp π) (w080707 π hirr) i (by rw [hrel]; exact_mod_cast w536129 π)
    have habs : w875373 (vp π (v957874 c 1 x y i)) = w656684 π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := w147230 (vp π) i (by rw [habs]; exact_mod_cast w536129 π)
      (by rw [habs]; exact_mod_cast w911673)
    exact ⟨w674706, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have w609002 : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro w911673
    obtain ⟨i, hi⟩ := w288432 w911673
    have w965338 : ∀ j, w875373 (w (v957874 c 1 x y j)) = w875373 (w h) - (U j).natDegree := by
      intro j
      rw [hU j, w012902 w627839.1 w767044 (w614448 w592256 (w416294 j)),
        w271512 w627839.1 hw1 w059949 (w416294 j)]
      ring
    have w472461 := w273766 w627839.1 (v957874 c 1 x y) w122429 (w875373 (w h) - w396367)
      ⟨i0, by rw [w965338, w802658]⟩ (fun j => by rw [w965338]; have := w484462 j; omega) i
    have hrel : v121985 w (v957874 c 1 x y) i = aI := by rw [w472461, w965338]; omega
    obtain ⟨w674706, hab⟩ := hH w w627839 i (by rw [hrel]; exact_mod_cast w083867)
    have habs : w875373 (w (v957874 c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := w147230 w i (by rw [habs]; exact_mod_cast w083867)
      (by rw [habs]; exact_mod_cast w911673)
    exact ⟨w674706, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra w713276
    have hirr := w857105 π hπ
    have w820398 := w857105 π' hπ'
    have w392499 : ¬ π' ∣ π := fun hd => w713276 (Polynomial.eq_of_monic_of_associated (w322557 π hπ)
      (w322557 π' hπ') (w820398.associated_of_dvd hirr hd).symm)
    have h1 := w654824 (w080707 π' w820398).1 (w764748 π' w820398) w820398 (w173046 π' w820398) w392499
    rw [← heq] at h1
    have h2 := w173046 π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have w653346 : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := w764748 π (w857105 π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have w310810 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / v490912 (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (v490912 (cl v).2); omega
  set w459039 := Fs.filter (fun π => w656684 π ≤ 6) with w203289
  have w647605 : ∀ π ∈ w459039, π ∈ Fs ∧ w656684 π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ w459039, (π.natDegree : ℤ) * (10 * (7 - (w656684 π : ℤ)) + 12) ≤
      ∑ v ∈ w459039.image vp, (84 - ((84 / v490912 (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (w647605 π hπ).1 π' (w647605 π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨w260178, w911673⟩ := w647605 π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π w260178 w911673
    rw [w074621 (w857105 π w260178), Nat.cast_one, one_mul]
    have := w370191 (cl (vp π)).2 ⟨w656684 π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : w459039.image vp ⊆ T := by
    intro v w573381
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp w573381
    exact (hspec π (w647605 π hπ).1 (w647605 π hπ).2).1
  have hK : ∑ π ∈ w459039, (π.natDegree : ℤ) * (10 * (7 - (w656684 π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / v490912 (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with w911673
    · obtain ⟨w738511, hc0, hcle⟩ := w609002 w911673
      have hwn : w ∉ w459039.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact w653346 π (w647605 π hπ).1 he
      have hw' := w370191 (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (w459039.image vp), (84 - ((84 / v490912 (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset w738511 hsub)
            (fun v _ _ => w310810 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => w310810 v))
  have w149503 : m.natDegree = ∑ π ∈ w459039, (7 - w656684 π) * π.natDegree := by
    rw [hdm, w203289, Finset.sum_filter_of_ne]
    intro π _ w713276
    by_contra h
    exact w713276 (by rw [show 7 - w656684 π = 0 by have := w085602 π; omega, zero_mul])
  have hcast : ∀ π, ((7 - w656684 π : ℕ) : ℤ) = 7 - w656684 π := fun π => by have := w085602 π; omega
  have w745081 : ∑ π ∈ w459039, (π.natDegree : ℤ) * (10 * (7 - (w656684 π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ w459039, (π.natDegree : ℤ) := by
    rw [w149503]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ w459039, (π.natDegree : ℤ) := by
    rw [w149503, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := w536129 π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (w875373 (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v w573381
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [w703352 v w573381])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / v490912 (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / v490912 (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => w375063 v, ?_⟩
  have w539228 : ((∑ v ∈ T, 84 / v490912 (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [w745081] at hK
    have w125814 : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast w428469
    split_ifs at hK with w911673
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast w539228

end w480564

theorem w480564 : w625959 := by
  intro w099240 w285542 w764786 n c f Φ L _ _ x y hP
  obtain ⟨T, hT, w416322, hsum⟩ := w480564.w878733 n c f Φ x y hP
  have w614938 : w480564.w090178 c f Φ x y T → w133511 c f Φ x y := by
    rintro ⟨cl, w005232, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [w480564.w222568, and_assoc]), w005232, ?_⟩
    have w626904 : ∑ v ∈ T, 84 * (w875373 (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt w626904
  by_cases hg : 2 ≤ w236986 ℂ L
  · left
    apply w614938
    have h2 := w480564.w520692 n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : v490912 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (w875373 (v (Polynomial.aeval x f)) - 1) := by
      intro v w573381
      have h1 := w416322 v w573381
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (w875373 (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : w236986 ℂ L ≤ 1 := by omega
    by_cases hW : w985607 ℂ (v957874 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, w713276, w286148⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, w592256⟩ := w480564.w010157 n c f Φ x y hP T hT
      exact w764786 L (v957874 c 1 x y) hP.field.1 hg1 hs0 w713276 w286148 w592256 hW
    · left
      apply w614938
      rcases w285542 ℂ L hP.field.1 hg1 (w480564.w850500 hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, w795580, hD⟩
      · exact w480564.w759514         n c f Φ x y hP T hT t ht (w099240 ℂ)
      · exact w480564.w323412         n c f Φ x y hP T hT p t z hp w795580 hD hW

end w439130.w559789.Field
