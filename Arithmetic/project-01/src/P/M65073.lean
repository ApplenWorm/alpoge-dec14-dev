module
public import P.M74831

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial IsLocalRing

section Core

variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [IsLocalHom (algebraMap A B)]

private theorem w246624 [Module.Finite A B] [Module.Free A B] [FaithfulSMul A B]
    (l : ℕ) (hl : l.Prime) (w403622 : (l : A) ∈ maximalIdeal A)
    (hn : ¬ l ∣ Module.finrank A B) {π : A} (hπ : Irreducible π) {ϖ : B} (hϖ : Irreducible ϖ) :
    ∃ (e : ℕ) (u : B), IsUnit u ∧ algebraMap A B π = ϖ ^ e * u ∧ ¬ l ∣ e ∧
      Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
      FiniteDimensional (ResidueField A) (ResidueField B) := by
  classical
  have w429795 : algebraMap A B π ≠ 0 := fun h0 =>
    hπ.ne_zero ((FaithfulSMul.algebraMap_injective A B) (by rw [h0, map_zero]))
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w429795 hϖ
  have w190203 : maximalIdeal B ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have w187270 : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hu, hϖ.maximalIdeal_eq,
      Ideal.span_singleton_pow, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]
  have hsub : ∀ Q : (maximalIdeal A).primesOver B, Q.1 = maximalIdeal B := by
    rintro ⟨Q, hQp, hQl⟩
    have w307765 : Q ≠ ⊥ := fun hQ => w429795 (by
      have h1 : π ∈ Q.under A := hQl.over ▸ (mem_maximalIdeal _).2 hπ.not_isUnit
      rwa [Ideal.under_def, Ideal.mem_comap, hQ, Ideal.mem_bot] at h1)
    exact IsLocalRing.eq_maximalIdeal (hQp.isMaximal w307765)
  have w669221 : maximalIdeal B ∈ (maximalIdeal A).primesOver B := ⟨inferInstance, inferInstance⟩
  have : Subsingleton ((maximalIdeal A).primesOver B) :=
    ⟨fun a b => Subtype.ext ((hsub a).trans (hsub b).symm)⟩
  have : Fintype ((maximalIdeal A).primesOver B) :=
    ((Set.finite_singleton (maximalIdeal B)).subset fun Q hQ => hsub ⟨Q, hQ⟩).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
  rw [Fintype.sum_subsingleton _ ⟨maximalIdeal B, w669221⟩] at hsum
  dsimp only at hsum
  have hpne : (maximalIdeal A).map (algebraMap A B) ≠ ⊥ := w187270 ▸ pow_ne_zero e w190203
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (maximalIdeal A) (maximalIdeal B) hpne,
    w187270, multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime w190203 inferInstance),
    Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) (maximalIdeal B)] at hsum
  have hf : ¬ l ∣ Module.finrank (ResidueField A) (ResidueField B) := fun h =>
    hn (hsum ▸ dvd_mul_of_dvd_right h e)
  have he : ¬ l ∣ e := fun h => hn (hsum ▸ dvd_mul_of_dvd_left h _)
  have hfin : FiniteDimensional (ResidueField A) (ResidueField B) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ dvd_zero l))
  have : CharP (ResidueField A) l := by
    rwa [CharP.charP_iff_prime_eq_zero hl, ← map_natCast (residue A), residue_eq_zero_iff]
  have : ExpChar (ResidueField A) l := ExpChar.prime hl
  obtain ⟨k, hk⟩ := finInsepDegree_eq_pow (ResidueField A) (ResidueField B) l
  have hsep : Algebra.IsSeparable (ResidueField A) (ResidueField B) := by
    rw [isSeparable_iff_finInsepDegree_eq_one, hk]
    rcases k with _ | k
    · rfl
    · exfalso
      apply hf
      rw [← Field.finSepDegree_mul_finInsepDegree, hk, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact ⟨e, u, u.isUnit, by rw [hu, mul_comm], he, hsep, hfin⟩

private theorem w503248 (P : A[X]) (x : B) :
    residue B (aeval x P) = aeval (residue B x) (P.map (residue A)) := by
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map]
  congr 1

private theorem w340605 [HenselianLocalRing B]
    (hsep : Algebra.IsSeparable (ResidueField A) (ResidueField B))
    (hfin : FiniteDimensional (ResidueField A) (ResidueField B)) :
    ∃ (h : A[X]) (ω : B), h.Monic ∧ aeval ω h = 0 ∧ IsUnit (aeval ω (derivative h)) ∧
      ∀ b : B, ∃ c ∈ Algebra.adjoin A {ω}, b - c ∈ maximalIdeal B := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ResidueField A) (ResidueField B)
  have hint : IsIntegral (ResidueField A) α := Algebra.IsSeparable.isIntegral _ α
  have hgm : (minpoly (ResidueField A) α).Monic := minpoly.monic hint
  have hgs : (minpoly (ResidueField A) α).Separable := Algebra.IsSeparable.isSeparable _ α
  obtain ⟨q, hq⟩ := map_surjective (residue A) residue_surjective (minpoly (ResidueField A) α)
  obtain ⟨h, w428092, -, w295639⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts _ |>.2 ⟨q, hq⟩) hgm
  obtain ⟨b₀, hb₀⟩ := residue_surjective α
  have w197245 : ∀ x : B, residue B x = α → IsUnit (aeval x (derivative h)) := fun x hx => by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, w503248,
      ← derivative_map, w428092, hx]
    exact hgs.aeval_derivative_ne_zero (minpoly.aeval _ α)
  obtain ⟨ω, w432456, hω⟩ := HenselianLocalRing.is_henselian (h.map (algebraMap A B))
    (w295639.map _) b₀ (by
      rw [eval_map_algebraMap, ← residue_eq_zero_iff, w503248, w428092, hb₀]
      exact minpoly.aeval _ α) (by
      rw [derivative_map, eval_map_algebraMap]
      exact w197245 b₀ hb₀)
  have w504979 : residue B ω = α := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hω
    rw [hω, hb₀]
  refine ⟨h, ω, w295639, by rwa [IsRoot, eval_map_algebraMap] at w432456, w197245 ω w504979, fun b => ?_⟩
  have hb : residue B b ∈ (IntermediateField.adjoin (ResidueField A) {α}).toSubalgebra := by
    rw [hα]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, hp⟩ := hb
  obtain ⟨P, hP⟩ := map_surjective (residue A) residue_surjective p
  refine ⟨aeval ω P, aeval_mem_adjoin_singleton A ω, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, w503248, hP, w504979, sub_eq_zero]
  exact hp.symm

private theorem w441170 {R : Type*} [CommRing R] [IsLocalRing R] {l e : ℕ}
    (hl : l.Prime) (w633280 : (l : R) ∈ maximalIdeal R) (he : ¬ l ∣ e) : IsUnit (e : R) := by
  obtain ⟨a, b, hab⟩ : IsCoprime (e : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 he)
  have h1 : (a : R) * e + (b : R) * l = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : R)) hab
  by_contra w713276
  have hm : (e : R) ∈ maximalIdeal R := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 w713276)
  have h2 : (1 : R) ∈ maximalIdeal R :=
    h1 ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ w633280)
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h2)

private theorem w425113 {R : Type*} [CommRing R] [IsLocalRing R]
    {a c : R} (ha : IsUnit a) (h : a - c ∈ maximalIdeal R) : IsUnit c := by
  by_contra hc
  have hc' : c ∈ maximalIdeal R := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hc)
  have ha' : a ∈ maximalIdeal R := by simpa using Ideal.add_mem _ h hc'
  exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 ha') ha

omit [IsDomain B] [IsDiscreteValuationRing B] in
private theorem w217405 [HenselianLocalRing B] {ω : B}
    (hres : ∀ b : B, ∃ c ∈ Algebra.adjoin A {ω}, b - c ∈ maximalIdeal B)
    (l : ℕ) (hl : l.Prime) (w403622 : (l : A) ∈ maximalIdeal A) {π : A} {w287526 u : B} {e : ℕ}
    (hu : IsUnit u) (w031836 : Irreducible w287526) (he : ¬ l ∣ e) (hπ : algebraMap A B π = w287526 ^ e * u) :
    ∃ ϖ w : B, Irreducible ϖ ∧ IsUnit w ∧ w ∈ Algebra.adjoin A {ω} ∧
      ϖ ^ e = algebraMap A B π * w := by
  have w894817 : (l : B) ∈ maximalIdeal B := by
    simpa using map_nonunit (algebraMap A B) _ w403622
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero l)
  obtain ⟨c, w970366, hc⟩ := hres ↑hu.unit⁻¹
  have hcu : IsUnit c := w425113 (Units.isUnit _) hc
  have huc : u * c - 1 ∈ maximalIdeal B := by
    have h' : u * c - 1 = -(u * (↑hu.unit⁻¹ - c)) := by
      rw [mul_sub, hu.mul_val_inv]
      ring
    rw [h']
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ hc)
  obtain ⟨y, hy, hy1⟩ := HenselianLocalRing.is_henselian (X ^ e - C (u * c))
    (monic_X_pow_sub_C _ he0) 1 (by simpa using (Ideal.neg_mem_iff _).2 huc)
    (by simpa [derivative_X_pow] using w441170 hl w894817 he)
  have w003997 : IsUnit y :=
    w425113 isUnit_one (by simpa using (Ideal.neg_mem_iff _).2 hy1)
  have hy' : y ^ e = u * c := by simpa [sub_eq_zero] using hy
  refine ⟨w287526 * y, c, (irreducible_mul_isUnit w003997).2 w031836, hcu, w970366, ?_⟩
  rw [mul_pow, hy', hπ]
  ring

omit [IsLocalHom (algebraMap A B)] in
private theorem w307665 [Module.Finite A B] {ω ϖ w : B}
    (hres : ∀ b : B, ∃ c ∈ Algebra.adjoin A {ω}, b - c ∈ maximalIdeal B) {π : A}
    (hπ : Irreducible π) (hϖ : Irreducible ϖ) {e : ℕ}
    (heq : ϖ ^ e = algebraMap A B π * w) : Algebra.adjoin A {ω, ϖ} = ⊤ := by
  set C := Algebra.adjoin A ({ω, ϖ} : Set B)
  have w649706 : Algebra.adjoin A {ω} ≤ C := Algebra.adjoin_mono (by simp)
  have w415278 : ϖ ∈ C := Algebra.subset_adjoin (by simp)
  have hmax : maximalIdeal B = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have w424931 : ∀ k : ℕ, ∀ b : B, ∃ c ∈ C, ∃ d : B, b = c + ϖ ^ k * d := by
    intro k
    induction k with
    | zero => exact fun b => ⟨0, C.zero_mem, b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨c, hc, d, rfl⟩ := ih b
      obtain ⟨c', hc', hm⟩ := hres d
      rw [hmax, Ideal.mem_span_singleton'] at hm
      obtain ⟨d', hd'⟩ := hm
      refine ⟨c + ϖ ^ k * c', C.add_mem hc (C.mul_mem (C.pow_mem w415278 k) (w649706 hc')), d', ?_⟩
      rw [pow_succ]
      linear_combination (-ϖ ^ k) * hd'
  have w793743 : π ∈ maximalIdeal A := (mem_maximalIdeal π).2 (mem_nonunits_iff.2 hπ.not_isUnit)
  have htop : (⊤ : Submodule A B) ≤ Subalgebra.toSubmodule C ⊔ maximalIdeal A • ⊤ := by
    intro b _
    obtain ⟨c, hc, d, rfl⟩ := w424931 e b
    rw [heq]
    refine Submodule.add_mem_sup hc ?_
    rw [show algebraMap A B π * w * d = π • (w * d) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem_smul w793743 Submodule.mem_top
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge htop
  exact eq_top_iff.2 fun b _ => hle Submodule.mem_top

private theorem w208346 [HenselianLocalRing B] [Module.Finite A B] [Module.Free A B]
    [FaithfulSMul A B] (l : ℕ) (hl : l.Prime) (w403622 : (l : A) ∈ maximalIdeal A)
    (hn : ¬ l ∣ Module.finrank A B) :
    ∃ (h : A[X]) (ω ϖ w : B) (π : A) (e : ℕ), h.Monic ∧ aeval ω h = 0 ∧
      IsUnit (aeval ω (derivative h)) ∧ π ≠ 0 ∧ ¬ l ∣ e ∧ ϖ ^ e = algebraMap A B π * w ∧
      IsUnit w ∧ w ∈ Algebra.adjoin A {ω} ∧ Algebra.adjoin A {ω, ϖ} = ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨w287526, w031836⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨e, u, hu, w601777, he, hsep, hfin⟩ := w246624 l hl w403622 hn hπ w031836
  obtain ⟨h, ω, w295639, w432456, w197245, hres⟩ := w340605 (A := A) (B := B) hsep hfin
  obtain ⟨ϖ, w, hϖ, hw, w056385, heq⟩ :=
    w217405 hres l hl w403622 hu w031836 he w601777
  exact ⟨h, ω, ϖ, w, π, e, w295639, w432456, w197245, hπ.ne_zero, he, heq, hw, w056385,
    w307665 hres hπ hϖ heq⟩

end Core

section w198344

variable {F₀ K : Type} [Field F₀] [Field K] [Algebra F₀ K]

private def w127400 (E : IntermediateField F₀ K) (O : ValuationSubring K) :
    O.comap (algebraMap F₀ K) →+* O.comap (algebraMap E K) :=
  ((algebraMap F₀ E).comp (O.comap (algebraMap F₀ K)).subtype).codRestrict _ fun a => by
    change algebraMap E K (algebraMap F₀ E a) ∈ O
    rw [← IsScalarTower.algebraMap_apply]
    exact a.2

private def w697746 {F₁ F₂ : Type} [Field F₁] [Field F₂] (σ : F₁ ≃+* F₂)
    (W : ValuationSubring F₁) (V : ValuationSubring F₂) (h : ∀ x, x ∈ W ↔ σ x ∈ V) : W ≃+* V where
  toFun x := ⟨σ x.1, (h x.1).1 x.2⟩
  invFun y := ⟨σ.symm y, (h _).2 (by rw [σ.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)

private theorem w987660 {R S : Type} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (σ : R ≃+* S) : HenselianLocalRing S := by
  have : IsLocalRing S := σ.isLocalRing
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  have w000881 : ∀ (g : S[X]) (x : S), (g.map (σ.symm : S →+* R)).eval (σ.symm x) = σ.symm (g.eval x) :=
    fun g x => by rw [eval_map]; exact eval₂_at_apply (σ.symm : S →+* R) x
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map (σ.symm : S →+* R))
    (hf.map _) (σ.symm a₀) (by
      rw [w000881, mem_maximalIdeal, mem_nonunits_iff, MulEquiv.isUnit_map]
      exact h₁) (by
      rw [derivative_map, w000881]
      exact h₂.map σ.symm)
  refine ⟨σ a, ?_, ?_⟩
  · have := w000881 f (σ a)
    rw [σ.symm_apply_apply] at this
    rw [IsRoot, ← σ.symm.injective.eq_iff, ← this, map_zero]
    exact ha
  · rw [mem_maximalIdeal, mem_nonunits_iff] at ha' ⊢
    refine fun hu => ha' ?_
    rw [← σ.symm_apply_apply a, ← map_sub]
    exact hu.map σ.symm

private theorem w567977 [CharZero F₀] (hD : w342413)
    (hH : w334898) (E : IntermediateField F₀ K) (O : ValuationSubring K)
    [FiniteDimensional F₀ E] (w257657 : IsDiscreteValuationRing (O.comap (algebraMap F₀ K)))
    (w476806 : HenselianLocalRing (O.comap (algebraMap F₀ K))) :
    IsDiscreteValuationRing (O.comap (algebraMap E K)) ∧
      HenselianLocalRing (O.comap (algebraMap E K)) := by
  set B := O.comap (algebraMap E K) with w332491
  let σ : F₀ ≃+* (⊥ : IntermediateField F₀ E) :=
    (IntermediateField.botEquiv F₀ E).symm.toRingEquiv
  have hσ : ∀ x : F₀, algebraMap (⊥ : IntermediateField F₀ E) E (σ x) = algebraMap F₀ E x :=
    fun x => congrArg Subtype.val ((IntermediateField.botEquiv F₀ E).symm.commutes x)
  let eA := w697746 σ (O.comap (algebraMap F₀ K))
    (B.comap (algebraMap (⊥ : IntermediateField F₀ E) E)) fun x => by
      simp only [w332491, ValuationSubring.mem_comap]
      rw [hσ, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional (⊥ : IntermediateField F₀ E) E :=
    Module.Finite.of_restrictScalars_finite F₀ _ _
  have h1 := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eA
  have h2 := w987660 eA
  have w177687 := hD F₀ E ⊥ B inferInstance h1 ⊤ bot_le
  have w185222 := hH F₀ E ⊥ B inferInstance h1 h2 ⊤ bot_le
  let τ : (⊤ : IntermediateField F₀ E) ≃+* E := IntermediateField.topEquiv.toRingEquiv
  let eB := w697746 τ (B.comap (algebraMap (⊤ : IntermediateField F₀ E) E)) B
    fun x => Iff.rfl
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eB,
    w987660 eB⟩

private theorem w110238 {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a b : R} (ha : a ≠ 0) (ha' : ¬ IsUnit a) (hb : b ≠ 0) :
    ∃ n : ℕ, b ∣ a ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨i, hi⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hϖ
  have w802658 : i ≠ 0 := fun h => ha' (hi.isUnit_iff.2 (by simp [h]))
  refine ⟨j, hj.dvd_iff_dvd_left.2 ?_⟩
  rw [(hi.pow_pow (n := j)).dvd_iff_dvd_right, ← pow_mul]
  exact pow_dvd_pow ϖ (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero w802658))

private theorem w333042 {E : Type} [Field E] [Algebra F₀ E]
    [Algebra.IsIntegral F₀ E] (V : ValuationSubring E)
    (hV : ∀ y : F₀, algebraMap F₀ E y ∈ V) (y : E) : y ∈ V := by
  obtain ⟨p, hp, hpy⟩ := Algebra.IsIntegral.isIntegral (R := F₀) y
  let g : F₀ →+* V := (algebraMap F₀ E).codRestrict V hV
  have hint : IsIntegral V y := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpy
  obtain ⟨v, w573381⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← w573381]
  exact v.2

private theorem w116817 (hU : w254701)
    (E : IntermediateField F₀ K) (O : ValuationSubring K) [FiniteDimensional F₀ E]
    (w257657 : IsDiscreteValuationRing (O.comap (algebraMap F₀ K)))
    (w476806 : HenselianLocalRing (O.comap (algebraMap F₀ K))) :
    letI := (w127400 E O).toAlgebra
    Algebra.IsIntegral (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) := by
  let := (w127400 E O).toAlgebra
  let f : O.comap (algebraMap F₀ K) →+* E :=
    (algebraMap F₀ E).comp (O.comap (algebraMap F₀ K)).subtype
  have hcomap : (O.comap (algebraMap E K)).comap (algebraMap F₀ E) =
      O.comap (algebraMap F₀ K) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hmem : ∀ V : ValuationSubring E, Set.range f ⊆ V.toSubring →
      ∀ x : O.comap (algebraMap E K), (x : E) ∈ V := by
    intro V hV x
    by_cases hVc : V.comap (algebraMap F₀ E) = (O.comap (algebraMap E K)).comap (algebraMap F₀ E)
    · have w891593 : HenselianLocalRing ((O.comap (algebraMap E K)).comap (algebraMap F₀ E)) := by
        rw [hcomap]
        exact w476806
      have := hU F₀ E (Algebra.IsAlgebraic.of_finite F₀ E) _ _ w891593 hVc.symm
      rw [← this]
      exact x.2
    · rw [hcomap] at hVc
      have hle : O.comap (algebraMap F₀ K) ≤ V.comap (algebraMap F₀ E) := fun a ha =>
        hV ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨z, hzV, w338755⟩ : ∃ z : F₀, z ∈ V.comap (algebraMap F₀ E) ∧
          z ∉ O.comap (algebraMap F₀ K) := by
        by_contra hcon
        push Not at hcon
        exact hVc (le_antisymm hcon hle)
      have w333658 : z ≠ 0 := fun h => w338755 (h ▸ (O.comap (algebraMap F₀ K)).zero_mem)
      have hzi : z⁻¹ ∈ O.comap (algebraMap F₀ K) :=
        ((O.comap (algebraMap F₀ K)).mem_or_inv_mem z).resolve_left w338755
      have w264725 : ∀ y : F₀, algebraMap F₀ E y ∈ V := by
        intro y
        by_cases hyA : y ∈ O.comap (algebraMap F₀ K)
        · exact hV ⟨⟨y, hyA⟩, rfl⟩
        have hy0 : y ≠ 0 := fun h => hyA (h ▸ (O.comap (algebraMap F₀ K)).zero_mem)
        have hyi : y⁻¹ ∈ O.comap (algebraMap F₀ K) :=
          ((O.comap (algebraMap F₀ K)).mem_or_inv_mem y).resolve_left hyA
        let a : O.comap (algebraMap F₀ K) := ⟨z⁻¹, hzi⟩
        let b : O.comap (algebraMap F₀ K) := ⟨y⁻¹, hyi⟩
        have ha0 : a ≠ 0 := fun h => inv_ne_zero w333658 (congrArg Subtype.val h)
        have w055743 : b ≠ 0 := fun h => inv_ne_zero hy0 (congrArg Subtype.val h)
        have ha' : ¬ IsUnit a := fun hu => by
          obtain ⟨c, hc⟩ := hu.exists_right_inv
          have h1 : z⁻¹ * (c : F₀) = 1 := by simpa [a] using congrArg Subtype.val hc
          exact w338755 (by rw [← inv_inv z, ← eq_inv_of_mul_eq_one_right h1]; exact c.2)
        obtain ⟨n, c, hc⟩ := w110238 ha0 ha' w055743
        have w726112 : y = (c : F₀) * z ^ n := by
          have hcF : (z⁻¹) ^ n = y⁻¹ * (c : F₀) := by simpa [a, b] using congrArg Subtype.val hc
          have w815141 : z ^ n ≠ 0 := pow_ne_zero n w333658
          rw [inv_pow] at hcF
          field_simp at hcF
          linear_combination hcF
        rw [w726112, map_mul, map_pow]
        exact V.mul_mem _ _ (hV ⟨c, rfl⟩) (V.pow_mem hzV n)
      exact w333042 V w264725 x
  have w682047 : Subring.closure (Set.range f) = f.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  constructor
  intro x
  have hx : (x : E) ∈ (integralClosure (Subring.closure (Set.range f)) E).toSubring := by
    rw [← iInf_valuationSubring_superset]
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hmem V hV x
  obtain ⟨p, hp, hpx⟩ := (hx : IsIntegral _ (x : E))
  let φ : O.comap (algebraMap F₀ K) →+* Subring.closure (Set.range f) :=
    f.codRestrict _ fun a => Subring.subset_closure ⟨a, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [w682047] at hy
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic (Polynomial.lifts_iff_coeff_lifts p |>.2
      fun n => hφ _) hp
  refine ⟨q, hqm, ?_⟩
  apply Subtype.val_injective
  rw [ZeroMemClass.coe_zero, ← hpx, ← hq, Polynomial.eval₂_map]
  exact Polynomial.hom_eval₂ q _ (O.comap (algebraMap E K)).subtype x

private theorem w110330 [CharZero F₀] (E : IntermediateField F₀ K)
    (O : ValuationSubring K) [FiniteDimensional F₀ E]
    (w257657 : IsDiscreteValuationRing (O.comap (algebraMap F₀ K))) :
    letI := (w127400 E O).toAlgebra
    Algebra.IsIntegral (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) →
    Module.Finite (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) ∧
      Module.Free (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) ∧
      Module.finrank (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) =
        Module.finrank F₀ E ∧
      IsLocalHom (algebraMap (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K))) ∧
      FaithfulSMul (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) := by
  intro hint
  let _ : Algebra (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) :=
    (w127400 E O).toAlgebra
  have : IsScalarTower (O.comap (algebraMap F₀ K)) F₀ E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (O.comap (algebraMap F₀ K)) (O.comap (algebraMap E K)) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hic : IsIntegralClosure (O.comap (algebraMap E K)) (O.comap (algebraMap F₀ K)) E := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨p, w527694, hp⟩ := hx
      let φ : O.comap (algebraMap F₀ K) →+* O :=
        ((algebraMap F₀ K).comp (O.comap (algebraMap F₀ K)).subtype).codRestrict _ fun a => a.2
      have hint' : IsIntegral O (algebraMap E K x) := by
        refine ⟨p.map φ, w527694.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        have := congrArg (algebraMap E K) hp
        rw [Polynomial.hom_eval₂, map_zero] at this
        convert this using 2
        exact RingHom.ext fun _ => rfl
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
      refine ⟨⟨x, ?_⟩, rfl⟩
      change algebraMap E K x ∈ O
      rw [← hy]
      exact y.2
    · rintro ⟨y, rfl⟩
      exact (hint.isIntegral y).algebraMap
  have hinj : Function.Injective (algebraMap (O.comap (algebraMap F₀ K)) E) :=
    fun a b hab => Subtype.ext ((algebraMap F₀ E).injective hab)
  have : Module.IsTorsionFree (O.comap (algebraMap F₀ K)) E :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  refine ⟨IsIntegralClosure.finite (O.comap (algebraMap F₀ K)) F₀ E _,
    IsIntegralClosure.module_free (O.comap (algebraMap F₀ K)) F₀ E _,
    IsIntegralClosure.rank (O.comap (algebraMap F₀ K)) F₀ E _, ?_, ?_⟩
  · refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have hb' : (algebraMap F₀ K (a : F₀)) * algebraMap E K (b : E) = 1 := by
      have := congrArg (fun z : O.comap (algebraMap E K) => algebraMap E K (z : E)) hb
      simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this; exact this
    have ha0 : (a : F₀) ≠ 0 := fun h => zero_ne_one (by rwa [h, map_zero, zero_mul] at hb')
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : F₀)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
    change algebraMap F₀ K (a : F₀)⁻¹ ∈ O
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hb']
    exact b.2
  · rw [faithfulSMul_iff_algebraMap_injective]
    exact fun a b hab => Subtype.ext ((algebraMap F₀ E).injective
      (congrArg (fun z : O.comap (algebraMap E K) => (z : E)) hab))

end w198344

private theorem w243976 {F₀ K : Type} [Field F₀] [Field K] [Algebra F₀ K]
    (E : IntermediateField F₀ K) (O : ValuationSubring K) (S : Set (O.comap (algebraMap E K))) :
    letI := (w127400 E O).toAlgebra
    ∀ x ∈ Algebra.adjoin (O.comap (algebraMap F₀ K)) S,
      algebraMap E K (x : E) ∈ Subring.closure
        (Set.range (fun a : O.comap (algebraMap F₀ K) => algebraMap F₀ K (a : F₀)) ∪
          (fun s : O.comap (algebraMap E K) => algebraMap E K (s : E)) '' S) := by
  let := (w127400 E O).toAlgebra
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  | algebraMap a =>
    refine Subring.subset_closure (Or.inl ⟨a, ?_⟩)
    change algebraMap F₀ K a = algebraMap E K (algebraMap F₀ E a)
    rw [← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    change algebraMap E K ((x : E) + (y : E)) ∈ _
    rw [map_add]
    exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    change algebraMap E K ((x : E) * (y : E)) ∈ _
    rw [map_mul]
    exact Subring.mul_mem _ hx hy

theorem w067438 : w039321 := by
  intro hU hD hH L' K _ _ _ _ l hl F M O w630093 w257657 w476806 w795580 w924802 w724715
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L' F).injective
  set E : IntermediateField F K := IntermediateField.extendScalars w630093 with hE
  have hrank : IntermediateField.relfinrank F M = Module.finrank F E :=
    IntermediateField.relfinrank_eq_finrank_of_le w630093
  have : FiniteDimensional F E := by
    apply Module.finite_of_finrank_pos
    rw [← hrank]
    exact Nat.pos_of_ne_zero fun h0 => w795580 (h0 ▸ dvd_zero l)
  obtain ⟨w820104, w109179⟩ := w567977 hD hH E O w257657 w476806
  have hint := w116817 hU E O w257657 w476806
  let := (w127400 E O).toAlgebra
  obtain ⟨hfin, w559697, hfr, hloc, w363334⟩ := w110330 E O w257657 hint
  have w403622 : ((l : ℕ) : O.comap (algebraMap F K)) ∈
      IsLocalRing.maximalIdeal (O.comap (algebraMap F K)) := by
    refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => w724715 ?_
    obtain ⟨v, w573381⟩ := hu.exists_right_inv
    have h1 : (l : K) * ((v : F) : K) = 1 := by
      simpa using congrArg (fun z : O.comap (algebraMap F K) => ((z : F) : K)) w573381
    exact inv_eq_of_mul_eq_one_right h1 ▸ v.2
  have hn : ¬ l ∣ Module.finrank (O.comap (algebraMap F K)) (O.comap (algebraMap E K)) := by
    rw [hfr, ← hrank]
    exact w795580
  obtain ⟨h, ω, ϖ, w, π, e, w295639, w432456, w197245, w452736, he, heq, hw, w056385, htop⟩ :=
    w208346 (A := O.comap (algebraMap F K)) (B := O.comap (algebraMap E K)) l hl w403622 hn
  set ι : O.comap (algebraMap E K) →+* K :=
    (algebraMap E K).comp ((O.comap (algebraMap E K)).subtype) with hι
  have w706554 : ∀ b : O.comap (algebraMap E K), ι b ∈ O := fun b => b.2
  have w337739 : Function.Injective ι := fun x y hxy =>
    Subtype.val_injective ((algebraMap E K).injective hxy)
  have hcomp : ι.comp (algebraMap (O.comap (algebraMap F K)) (O.comap (algebraMap E K))) =
      (algebraMap F K).comp (algebraMap (O.comap (algebraMap F K)) F) := by
    ext a
    change algebraMap E K (algebraMap F E a) = algebraMap F K a
    rw [← IsScalarTower.algebraMap_apply]
  have w835976 : ∀ (p : (O.comap (algebraMap F K))[X]) (x : O.comap (algebraMap E K)),
      aeval (ι x) (p.map (algebraMap (O.comap (algebraMap F K)) F)) = ι (aeval x p) := by
    intro p x
    rw [aeval_def, eval₂_map, aeval_def, hom_eval₂, hcomp]
  have hunit : ∀ u : O.comap (algebraMap E K), IsUnit u → ι u ≠ 0 ∧ (ι u)⁻¹ ∈ O := by
    rintro _ ⟨u, rfl⟩
    have h1 : ι u * ι ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
    have h0 : ι u ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact ⟨h0, by rw [inv_eq_of_mul_eq_one_right h1]; exact w706554 _⟩
  have hsub := w243976 E O
  refine ⟨h.map (algebraMap (O.comap (algebraMap F K)) F), ι ω, ι ϖ, ι w,
    algebraMap (O.comap (algebraMap F K)) F π, e, w295639.map _,
    fun i => ?_, w706554 ω, ?_, ?_, ?_, π.2, ?_, w706554 ϖ, he, ?_, ?_, ?_,
    ?_⟩
  · rw [coeff_map]; exact (h.coeff i).2
  · rw [w835976, w432456, map_zero]
  · rw [derivative_map, w835976]; exact (hunit _ w197245).1
  · rw [derivative_map, w835976]; exact (hunit _ w197245).2
  · exact fun h0 => w452736 (Subtype.val_injective h0)
  · rw [← map_pow, heq, map_mul]
    congr 1
  · exact (hunit _ hw).2
  · have := hsub {ω} w w056385
    rwa [Set.image_singleton] at this
  · intro u w450696 w204069
    have w281942 : u ∈ E := w450696
    have := hsub {ω, ϖ} ⟨⟨u, w281942⟩, w204069⟩ (htop ▸ Algebra.mem_top)
    rwa [Set.image_pair] at this

end w439130.w611278
