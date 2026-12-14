import P.M84228
import P.M39056
import P.M73002
import P.M59692

noncomputable section
namespace w387988.w430892
namespace w257916
open NumberField w403962.v227629

variable {p : ℕ} [Fact p.Prime]

section Ring
variable {E : Type} [Field E] (e : E →+* PadicAlgCl p)

def w083128 : ValuationSubring E where
  carrier := {a | ‖e a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    rcases le_total ‖e a‖ 1 with h | h
    · exact Or.inl h
    · right
      show ‖e a⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ h

theorem w130147 {a : E} : a ∈ w083128 e ↔ ‖e a‖ ≤ 1 := Iff.rfl

theorem v660855 {a b : E} : (w083128 e).valuation a ≤ (w083128 e).valuation b ↔ ‖e a‖ ≤ ‖e b‖ := by
  rw [ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) c.2
  · intro h
    by_cases hb : b = 0
    · subst hb
      refine ⟨0, ?_⟩
      simp only [map_zero, norm_zero, norm_le_zero_iff, map_eq_zero] at h
      simp [h]
    · refine ⟨⟨a / b, ?_⟩, div_mul_cancel₀ a hb⟩
      show ‖e (a / b)‖ ≤ 1
      rw [map_div₀, norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)

theorem v331342 {a : E} : (w083128 e).valuation a < 1 ↔ ‖e a‖ < 1 := by
  rw [← not_le, ← not_le, ← map_one (w083128 e).valuation, v660855, map_one, norm_one]

theorem v812223 {a b : E} : (w083128 e).valuation a = (w083128 e).valuation b ↔ ‖e a‖ = ‖e b‖ := by
  rw [le_antisymm_iff, le_antisymm_iff, v660855, v660855]

theorem w859962 {k : Type} [Field k] [Algebra k E] [Algebra.IsAlgebraic k E] (σ : E ≃ₐ[k] E)
    (a : E) : ∃ n : ℕ, 0 < n ∧ (σ ^ n) a = a := by
  classical
  have h0 : minpoly k a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have hmem : ∀ n : ℕ, (σ ^ n) a ∈ (minpoly k a).rootSet E := fun n => by
    rw [Polynomial.mem_rootSet]
    refine ⟨h0, ?_⟩
    rw [show (σ ^ n) a = (σ ^ n).toAlgHom a from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have : Finite ((minpoly k a).rootSet E) := ((minpoly k a).rootSet_finite E).to_subtype
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨(σ ^ n) a, hmem n⟩ :
    (minpoly k a).rootSet E))
  have h' : (σ ^ i) a = (σ ^ j) a := congrArg Subtype.val h
  have key : ∀ i j : ℕ, i < j → (σ ^ i) a = (σ ^ j) a → ∃ n : ℕ, 0 < n ∧ (σ ^ n) a = a := fun i j hij h =>
    ⟨j - i, by omega, (σ ^ i).injective (by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, h])⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt h'
  · exact key j i hlt h'.symm

theorem w628549 {k : Type} [Field k] [Algebra k E] [Algebra.IsAlgebraic k E] (σ : E ≃ₐ[k] E) (q : ℕ)
    (h : ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a - a ^ q)‖ < 1) : w038048 (w083128 e) q σ := by
  have hO : ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a)‖ ≤ 1 := fun a ha => by
    have h2 : ‖e (a ^ q)‖ ≤ 1 := by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    calc ‖e (σ a)‖ = ‖e (σ a - a ^ q) + e (a ^ q)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ max ‖e (σ a - a ^ q)‖ ‖e (a ^ q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (h a ha).le h2
  have w462571 : ∀ n : ℕ, ∀ a, ‖e a‖ ≤ 1 → ‖e ((σ ^ n) a)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hO a ha)
  refine ⟨fun a => ⟨hO a, fun ha => ?_⟩, fun a ha => (v331342 e).2 (h a ha)⟩
  obtain ⟨n, hn, hna⟩ := w859962 σ a
  have := w462571 (n - 1) (σ a) ha
  rwa [← AlgEquiv.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hna] at this

end Ring

section Frobenius
variable {E : Type} [Field E] [CharZero E]

instance w477344 (F : Type) [Field F] [Algebra F E] :
    SMulCommClass (E ≃ₐ[F] E) (𝓞 F) (𝓞 E) :=
  ⟨fun g a x => RingOfIntegers.ext (by
    rw [Algebra.smul_def, Algebra.smul_def]
    change g (algebraMap F E a * x) = algebraMap F E a * g x
    rw [map_mul, g.commutes])⟩

theorem w256331 [Algebra.IsAlgebraic ℚ E] (e : E →+* PadicAlgCl p) {F : Type} [Field F] [Algebra F E]
    (σ : E ≃ₐ[F] E) (q : ℕ) (w613992 : ∀ x : E, IsIntegral ℤ x → ‖e (σ x - x ^ q)‖ < 1) {a : E} (ha : ‖e a‖ ≤ 1) :
    ‖e (σ a - a ^ q)‖ < 1 := by
  have hai : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let M := IntermediateField.adjoin ℚ ({a} : Set E)
  have : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional hai
  have : NumberField M := ⟨⟩
  let ι : M →+* PadicAlgCl p := e.comp (algebraMap M E)
  obtain ⟨N, D, hD, w393929⟩ := w877358.w473960 ι
    (z := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩) ha
  set n : E := ((N : M) : E)
  set d : E := ((D : M) : E)
  have hn : IsIntegral ℤ n := N.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ M E)
  have hd : IsIntegral ℤ d := D.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ M E)
  have w437290 : a * d = n := congrArg Subtype.val w393929
  have hdn : ‖e d‖ = 1 := hD
  have w579870 : d ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hdn; exact zero_ne_one hdn
  have hnn : ‖e n‖ ≤ 1 := w728768 (hn.map e.toIntAlgHom)
  have h1 := w613992 n hn
  have h2 := w613992 d hd
  have w877104 : ‖e (d ^ q)‖ = 1 := by rw [map_pow, norm_pow, hdn, one_pow]
  have w274796 : ‖e (σ d)‖ = 1 := by
    rw [← w877104]
    refine w877358.w731530 ?_
    rw [w877104, ← map_sub, ← neg_sub, map_neg, norm_neg]
    exact h2
  have w732630 : σ d ≠ 0 := (map_ne_zero _).2 w579870
  have key : σ a - a ^ q = ((σ n - n ^ q) * d ^ q - n ^ q * (σ d - d ^ q)) / (σ d * d ^ q) := by
    have ha' : a = n / d := by rw [← w437290, mul_div_cancel_right₀ _ w579870]
    rw [ha', map_div₀, div_pow, div_sub_div _ _ w732630 (pow_ne_zero q w579870)]
    congr 1
    ring
  rw [key, map_div₀, norm_div, map_mul, norm_mul, w274796, w877104, mul_one, div_one, map_sub]
  refine w877358.w190484 ?_ ?_
  · rw [map_mul, norm_mul, w877104, mul_one]
    exact h1
  · rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (by rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hnn)
      (norm_nonneg _) h2

theorem w370557 (F : Type) [Field F] [Algebra F E] [IsGalois F E] :
    Algebra.IsInvariant (𝓞 F) (𝓞 E) (E ≃ₐ[F] E) := ⟨fun x hx => by
  have h1 : (x : E) ∈ (⊥ : IntermediateField F E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap F E).toIntAlgHom (algebraMap F E).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap F E q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem w365212 (F : Type) [Field F] [NumberField F] [Algebra F E] [IsAlgClosure F E]
    (e : E →+* PadicAlgCl p) : ∃ (σ : E ≃ₐ[F] E) (q : ℕ), 2 ≤ q ∧ ∀ a, ‖e a‖ ≤ 1 → ‖e (σ a - a ^ q)‖ < 1 := by
  classical
  have : IsGalois F E := IsAlgClosure.isGalois F E
  have := w370557 (E := E) F
  let _ : TopologicalSpace (𝓞 E) := ⊥
  have : DiscreteTopology (𝓞 E) := ⟨rfl⟩
  have : ContinuousSMul (E ≃ₐ[F] E) (𝓞 E) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := F) (x : E) using 2
    ext g
    exact RingOfIntegers.ext_iff
  have hint : Algebra.IsIntegral (𝓞 F) (𝓞 E) :=
    Algebra.IsInvariant.isIntegral_of_profinite (G := E ≃ₐ[F] E)
  let f : 𝓞 E →+* w083128 e := (algebraMap (𝓞 E) E).codRestrict (w083128 e) fun x =>
    w728768 (x.isIntegral_coe.map e.toIntAlgHom)
  let Q : Ideal (𝓞 E) := (IsLocalRing.maximalIdeal (w083128 e)).comap f
  have hQ : ∀ x : 𝓞 E, x ∈ Q ↔ ‖e x‖ < 1 := fun x => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
    exact v331342 e
  let P : Ideal (𝓞 F) := Q.under (𝓞 F)
  have hpP : (p : 𝓞 F) ∈ P := by
    show algebraMap (𝓞 F) (𝓞 E) p ∈ Q
    rw [map_natCast, hQ, show (((p : 𝓞 E)) : E) = p from map_natCast _ p, map_natCast,
      v106995.w013709]
  have hP0 : P ≠ ⊥ := fun h => (Fact.out : p.Prime).ne_zero (by
    have := h ▸ hpP
    exact_mod_cast Ideal.mem_bot.1 this)
  have w022361 : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have w544475 : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (𝓞 F) (𝓞 E))
    (algebraMap_isIntegral_iff.2 hint) Q w022361
  have : Finite (𝓞 F ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP0
  letI := Ideal.Quotient.field P
  letI := Ideal.Quotient.field Q
  obtain ⟨p', hc⟩ := CharP.exists (𝓞 F ⧸ P)
  cases nonempty_fintype (𝓞 F ⧸ P)
  obtain ⟨n, hp', hn⟩ := FiniteField.card (𝓞 F ⧸ P) p'
  have := CharP.of_ringHom_of_ne_zero (algebraMap (𝓞 F ⧸ P) (𝓞 E ⧸ Q)) p' hp'.ne_zero
  have : ExpChar (𝓞 E ⧸ Q) p' := .prime hp'
  have : PerfectField (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.perfectField (𝓞 F ⧸ P)
  let l : (𝓞 E ⧸ Q) ≃ₐ[𝓞 F ⧸ P] 𝓞 E ⧸ Q :=
    { __ := iterateFrobeniusEquiv (𝓞 E ⧸ Q) p' n,
      commutes' r := by
        dsimp [iterateFrobenius_def]
        rw [← map_pow, ← hn, FiniteField.pow_card] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := E ≃ₐ[F] E) P Q l
  have hx1 : ∀ x : 𝓞 E, σ.1 • x - x ^ (p' ^ (n : ℕ)) ∈ Q := fun x => by
    rw [← Ideal.Quotient.eq]
    have := DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)
    rw [Ideal.Quotient.stabilizerHom_apply, Subgroup.smul_def] at this
    rw [this, map_pow]
    exact iterateFrobeniusEquiv_apply (𝓞 E ⧸ Q) p' n _
  have hx2 : ∀ x : 𝓞 E, ((σ.1 • x - x ^ (p' ^ (n : ℕ)) : 𝓞 E) : E) = σ.1 (x : E) - (x : E) ^ (p' ^ (n : ℕ)) :=
    fun x => by push_cast; rfl
  have w613992 : ∀ x : E, IsIntegral ℤ x → ‖e (σ.1 x - x ^ (p' ^ (n : ℕ)))‖ < 1 := fun x hx => by
    convert (hQ _).1 (hx1 ⟨x, hx⟩) using 3
    exact (hx2 ⟨x, hx⟩).symm
  refine ⟨σ.1, p' ^ (n : ℕ), hp'.two_le.trans (Nat.le_self_pow n.ne_zero _), fun a ha => ?_⟩
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ F E
  exact w256331 e σ.1 _ w613992 ha

end Frobenius

section Values

theorem w770582 (K : w982096) [NumberField K] (eA : w456366 →+* PadicAlgCl p) :
    ∃ (π : w456366) (N : ℕ), ∀ w ∈ K, (p : ℝ)⁻¹ ≤ ‖eA w‖ → ‖eA w‖ ≤ 1 → ∃ m < N, ‖eA w‖ = ‖eA π‖ ^ m := by
  let ι : K →+* PadicAlgCl p := eA.comp (algebraMap K w456366)
  obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K (w877358.w980628 ι)
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hc0 : 0 < ‖ι π‖ := norm_pos_iff.2 ((map_ne_zero ι).2 w452736)
  have hc1 : ‖ι π‖ ≤ 1 := (w877358.w309306 ι).1 (by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num)
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
  have hpn : ‖ι (p : K)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact v106995.w053594
  have hc : ‖ι π‖ < 1 := by
    refine lt_of_le_of_ne hc1 fun h => ?_
    have := w877358.w565840 ι hπ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : K) ≠ 0)
    rw [hpn, h, one_zpow] at this
    exact hp1.ne this
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp0 hc
  refine ⟨π, N, fun w hw hlo hhi => ?_⟩
  have w333658 : (⟨w, hw⟩ : K) ≠ 0 := fun h => by
    have : w = 0 := congrArg Subtype.val h
    rw [this, map_zero, norm_zero] at hlo
    exact absurd hlo (not_le.2 hp0)
  have hm := w877358.w565840 ι hπ w333658
  set m := -WithZero.log ((w877358.w980628 ι).valuation K ⟨w, hw⟩)
  change ‖eA w‖ = ‖ι π‖ ^ m at hm
  have hm0 : 0 ≤ m := by
    by_contra h
    have := one_lt_zpow_of_neg₀ hc0 hc (not_le.1 h)
    rw [← hm] at this
    exact absurd hhi (not_le.2 this)
  lift m to ℕ using hm0 with m' hm'
  rw [zpow_natCast] at hm
  refine ⟨m', ?_, hm⟩
  by_contra h
  have := pow_le_pow_of_le_one hc0.le hc.le (not_lt.1 h)
  rw [← hm] at this
  linarith

variable {k E : Type} [Field k] [NumberField k] [Field E] [CharZero E] [Algebra k E] [IsAlgClosure k E]

theorem w991856 (F : IntermediateField k E) [FiniteDimensional k F] (φ : E ≃ₐ[ℚ] w456366)
    (eA : w456366 →+* PadicAlgCl p) :
    w402338 (w083128 (eA.comp (φ : E →+* w456366))) p
      {τ | τ ∈ F.fixingSubgroup ∧ w038048 (w083128 (eA.comp (φ : E →+* w456366))) 1 τ} := by
  set w038366 := eA.comp (φ : E →+* w456366)
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  let F' : w982096 := (F.restrictScalars ℚ).map (φ : E →ₐ[ℚ] w456366)
  have hF : FiniteDimensional ℚ F := Module.Finite.trans k F
  have : FiniteDimensional ℚ (F.restrictScalars ℚ) := hF
  have : FiniteDimensional ℚ F' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap (F.restrictScalars ℚ) (φ : E →ₐ[ℚ] w456366)).toLinearEquiv
  have : NumberField F' := ⟨⟩
  have hmem : ∀ x ∈ F, φ x ∈ F' := fun x hx => ⟨x, hx, rfl⟩
  have step : ∀ a : E, (∀ τ ∈ {τ | τ ∈ F.fixingSubgroup ∧ w038048 (w083128 w038366) 1 τ}, τ a = a) →
      ∃ w : F', ‖w038366 a‖ = ‖eA w‖ := fun a ha => by
    refine w877358.w995603 F' p eA (φ a) fun g hg => ?_
    let τ : E ≃ₐ[k] E := AlgEquiv.ofRingEquiv (f := (φ.toRingEquiv.trans g.1).trans φ.symm.toRingEquiv)
      fun c => φ.injective (by
        change φ (φ.symm (g.1 (φ (algebraMap k E c)))) = φ (algebraMap k E c)
        rw [φ.apply_symm_apply]
        exact g.2 _ (hmem _ (F.algebraMap_mem c)))
    have hτ : ∀ x, φ (τ x) = g.1 (φ x) := fun x => φ.apply_symm_apply _
    have w517240 : τ ∈ {τ | τ ∈ F.fixingSubgroup ∧ w038048 (w083128 w038366) 1 τ} := by
      refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => φ.injective (by
        rw [hτ]; exact g.2 _ (hmem x hx)), w628549 w038366 τ 1 fun b hb => ?_⟩
      change ‖eA (φ (τ b - b ^ 1))‖ < 1
      rw [map_sub, hτ, map_pow]
      exact hg (φ b) hb
    rw [← hτ, ha τ w517240]
  obtain ⟨π, N, hN⟩ := w770582 F' eA
  refine ((Set.finite_Iio N).image fun m => (w083128 w038366).valuation (φ.symm (π ^ m))).subset ?_
  rintro γ ⟨hlo, hhi, a, ha, rfl⟩
  have hp : ‖w038366 (p : E)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact v106995.w053594
  rw [v660855, hp] at hlo
  rw [← map_one (w083128 w038366).valuation, v660855, map_one, norm_one] at hhi
  obtain ⟨w, hw⟩ := step a ha
  obtain ⟨m, hm, hmw⟩ := hN w w.2 (hw ▸ hlo) (hw ▸ hhi)
  refine ⟨m, hm, ?_⟩
  rw [v812223]
  change ‖eA (φ (φ.symm (π ^ m)))‖ = ‖w038366 a‖
  rw [φ.apply_symm_apply, map_pow, norm_pow, hw, hmw]

end Values

theorem w110024 : w257916 := by
  intro k E _ _ _ _ _ T
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] w456366 := IsAlgClosure.equiv ℚ E w456366
  have hd : ∀ t : E, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • t) := fun t =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic t)).exists_integral_multiple
  choose d w579870 hdi using hd
  obtain ⟨p, w386718, hp⟩ := Nat.exists_infinite_primes (T.sup fun t => (d t).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  let eA : w456366 →+* PadicAlgCl p := (IsAlgClosed.lift : w456366 →ₐ[ℚ] PadicAlgCl p).toRingHom
  let w038366 := eA.comp (φ : E →+* w456366)
  refine ⟨p, w083128 w038366, hp, ?_, fun t ht => ?_, fun F hF => ⟨?_, w991856 F φ eA⟩⟩
  · rw [v331342, map_natCast]
    exact v106995.w013709.2 dvd_rfl
  · have hlt : (d t).natAbs < p := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Finset.le_sup (f := fun t => (d t).natAbs + 1) ht).trans w386718)
    have := w728768 ((hdi t).map w038366.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, w625013 p (w579870 t) hlt, one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hσ⟩ := w365212 F w038366
    exact ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, w628549 w038366 _ q hσ⟩

end w257916
end w387988.w430892
