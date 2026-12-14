module
public import P.M38282
public import P.M67231
public import P.M09392

@[expose] public section

noncomputable section
namespace w387988.w897473.w861345
open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w914094 {t : K} (ht : t ≠ 0) {p : k[X]} {E : ℕ} (hp : p.natDegree ≤ E) :
    aeval t p * t⁻¹ ^ E = aeval t⁻¹ (reflect E p) := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (algebraMap k K) t E p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

theorem w241421 {p : k[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_reflect]
  have : revAt N i = i := by
    change (if i ≤ N then N - i else i) = i
    simp [not_le.mpr hi]
  rw [this]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)

theorem w950542 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

theorem w129262 {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  intro h
  exact ht (by simpa using h.inv)

theorem w184419 {t : K} (ht : Transcendental k t) {p q : k[X]} {D : ℕ}
    (h : aeval t p = aeval t⁻¹ q * t ^ D) : p.natDegree ≤ D := by
  by_cases hp : p = 0
  · simp [hp]
  have w846707 := w950542 ht
  have h1 := w914094 (inv_ne_zero w846707) (le_refl q.natDegree)
  rw [inv_inv] at h1
  have key : aeval t (p * X ^ q.natDegree) = aeval t (reflect q.natDegree q * X ^ D) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, h, ← h1]
    ring
  have heq := (transcendental_iff_injective.1 ht) key
  have h2 := natDegree_mul_X_pow q.natDegree hp
  have h3 := natDegree_mul_le (p := reflect q.natDegree q) (q := X ^ D)
  have h4 := w241421 (le_refl q.natDegree)
  rw [heq] at h2
  have h5 : (X ^ D : k[X]).natDegree ≤ D := natDegree_X_pow_le D
  omega

theorem w341737 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))

theorem w920797 {u f : K} (hu : u ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {u}) f) :
    ∃ D : ℕ, IsIntegral (Algebra.adjoin k {u⁻¹}) (f * u⁻¹ ^ D) := by
  obtain ⟨p, w527694, hp⟩ := hf
  have hc : ∀ i, ∃ q : k[X], ((p.coeff i : Algebra.adjoin k {u}) : K) = aeval u q := by
    intro i
    obtain ⟨q, hq⟩ := (SetLike.ext_iff.1 (Algebra.adjoin_singleton_eq_range_aeval k u) _).1
      (p.coeff i).2
    exact ⟨q, hq.symm⟩
  choose q hq using hc
  set n := p.natDegree
  set D := (Finset.range n).sup fun i => (q i).natDegree
  refine ⟨D, ?_⟩
  set P : K[X] := p.map (algebraMap (Algebra.adjoin k {u}) K)
  have w022361 : P.Monic := w527694.map _
  have w773064 : P.natDegree = n := w527694.natDegree_map _
  have hP : aeval f P = 0 := by
    rw [aeval_def, eval₂_map]
    exact hp
  set Q := P.scaleRoots (u⁻¹ ^ D)
  have hQ : aeval (u⁻¹ ^ D * f) Q = 0 := by
    have h := scaleRoots_aeval_eq_zero (r := u⁻¹ ^ D) hP
    rwa [Algebra.algebraMap_self, RingHom.id_apply] at h
  have w544475 : Q.Monic := (monic_scaleRoots_iff _).2 w022361
  have hmem : ∀ i, Q.coeff i ∈ Algebra.adjoin k {u⁻¹} := by
    intro i
    rw [coeff_scaleRoots, w773064]
    rcases lt_trichotomy i n with hi | rfl | hi
    · have w795580 : (q i).natDegree ≤ D := Finset.le_sup (f := fun i => (q i).natDegree)
        (Finset.mem_range.2 hi)
      have hci : P.coeff i = aeval u (q i) := by
        simp only [P, coeff_map]
        exact hq i
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hsplit : aeval u (q i) * (u⁻¹ ^ D) ^ (e + 1) =
          aeval u (q i) * u⁻¹ ^ D * (u⁻¹ ^ D) ^ e := by ring
      rw [hci, he, hsplit, w914094 hu w795580]
      exact Subalgebra.mul_mem _ (aeval_mem_adjoin_singleton k _)
        (Subalgebra.pow_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) _) _)
    · rw [Nat.sub_self, pow_zero, mul_one, ← w773064, w022361.coeff_natDegree]
      exact Subalgebra.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (w773064 ▸ hi), zero_mul]
      exact Subalgebra.zero_mem _
  have hlift : Q ∈ lifts (algebraMap (Algebra.adjoin k {u⁻¹}) K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, hmem i⟩, rfl⟩
  obtain ⟨Q', w575502, -, w369679⟩ := lifts_and_natDegree_eq_and_monic hlift w544475
  refine ⟨Q', w369679, ?_⟩
  rw [eval₂_eq_eval_map, w575502, mul_comm, ← coe_aeval_eq_eval]
  exact hQ

section w771132
open scoped IntermediateField.algebraAdjoinAdjoin

theorem w557687 {u : K} (hu : Transcendental k u) :
    IsPrincipalIdealRing (Algebra.adjoin k {u}) :=
  IsPrincipalIdealRing.of_surjective (algEquivOfTranscendental k u hu).toRingHom
    (algEquivOfTranscendental k u hu).surjective

theorem w013432 {u y : K} (hy : y ∈ Algebra.adjoin k {u}) :
    ∃ p : k[X], y = aeval u p := by
  obtain ⟨p, hp⟩ := (SetLike.ext_iff.1 (Algebra.adjoin_singleton_eq_range_aeval k u) _).1 hy
  exact ⟨p, hp.symm⟩

theorem w115234 {u f : K} (hu : Transcendental k u) (F : IntermediateField k K)
    (hF : F = k⟮u⟯) [FiniteDimensional F K] (hf : IsIntegral (Algebra.adjoin k {u}) f) :
    ∃ p : k[X], ((Algebra.trace F K f : F) : K) = aeval u p := by
  subst hF
  have := w557687 hu
  have h1 := Algebra.isIntegral_trace (L := k⟮u⟯) hf
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  obtain ⟨p, hp⟩ := w013432 y.2
  refine ⟨p, ?_⟩
  rw [← hy, ← hp]
  rfl

theorem w282683 {u f : K} (hu : Transcendental k u) (F : IntermediateField k K)
    (hF : F = k⟮u⟯) (hf : IsIntegral (Algebra.adjoin k {u}) f) (i : ℕ) :
    ∃ p : k[X], (((minpoly F f).coeff i : F) : K) = aeval u p := by
  subst hF
  have := w557687 hu
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮u⟯ hf, coeff_map]
  obtain ⟨p, hp⟩ := w013432 ((minpoly (Algebra.adjoin k {u}) f).coeff i).2
  exact ⟨p, hp⟩

theorem w861533 [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] :
    ∃ ω : Fin (Module.finrank k⟮t⟯ K) → K, (∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        ∃ c : Fin (Module.finrank k⟮t⟯ K) → k[X], f = ∑ l, aeval t (c l) * ω l := by
  have := w557687 ht
  let R := Algebra.adjoin k {t}
  let C := integralClosure R K
  have w559697 : Module.Free R C := IsIntegralClosure.module_free R k⟮t⟯ K C
  have hfin : Module.Finite R C := IsIntegralClosure.finite R k⟮t⟯ K C
  have hrank : Module.finrank R C = Module.finrank k⟮t⟯ K := IsIntegralClosure.rank R k⟮t⟯ K C
  let b := Module.finBasisOfFinrankEq R C hrank
  refine ⟨fun l => (b l : K), fun l => (b l).2, fun f hf => ?_⟩
  have hc : ∀ l, ∃ p : k[X], ((b.repr ⟨f, hf⟩ l : R) : K) = aeval t p :=
    fun l => w013432 (b.repr ⟨f, hf⟩ l).2
  choose c hc using hc
  refine ⟨c, ?_⟩
  have h := congrArg (fun x : C => (x : K)) (b.sum_repr ⟨f, hf⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hc l, Algebra.smul_def]
  rfl

end w771132

theorem w333857 {t f : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] (hA : IsIntegral (Algebra.adjoin k {t}) f)
    (hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f) : IsAlgebraic k f := by
  have hc : ∀ i, ((minpoly k⟮t⟯ f).coeff i) ∈ (algebraMap k k⟮t⟯).range := by
    intro i
    obtain ⟨p, hp⟩ := w282683 ht k⟮t⟯ rfl hA i
    obtain ⟨q, hq⟩ :=
      w282683 (w129262 ht) k⟮t⟯ (w341737 t).symm hB i
    have w795580 : p.natDegree ≤ 0 := w184419 ht (by rw [← hp, hq, pow_zero, mul_one])
    rw [eq_C_of_natDegree_le_zero w795580, aeval_C] at hp
    exact ⟨p.coeff 0, Subtype.ext hp.symm⟩
  have hlift : minpoly k⟮t⟯ f ∈ lifts (algebraMap k k⟮t⟯) := (lifts_iff_coeff_lifts _).2 hc
  obtain ⟨P, hP⟩ := hlift
  rw [coe_mapRingHom] at hP
  have hint : IsIntegral k⟮t⟯ f := Algebra.IsIntegral.isIntegral f
  refine ⟨P, fun h0 => minpoly.ne_zero hint (by rw [← hP, h0, Polynomial.map_zero]), ?_⟩
  rw [← aeval_map_algebraMap k⟮t⟯, hP, minpoly.aeval]

theorem w635454 [CharZero k] {t : K} (ht : Transcendental k t) :
    ∃ D : Derivation k K K, D t = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let K₀ : IntermediateField ℚ K := (algebraMap k K).fieldRange.toIntermediateField
    fun q => ⟨(q : k), by simp⟩
  have hT : Transcendental K₀ t := by
    intro h
    apply ht
    let f : k →+* K₀ := (algebraMap k K).codRestrict K₀ fun c => ⟨c, rfl⟩
    refine IsAlgebraic.of_ringHom_of_comp_eq f (RingHom.id K) h ?_ Function.injective_id
      (RingHom.ext fun c => rfl)
    rintro ⟨y, c, rfl⟩
    exact ⟨c, rfl⟩
  obtain ⟨E, w076856, w400209⟩ :=
    w439130.V.v651840.v155653.w001747 w439130.V.w850248.w207820 K₀ hT
  have hk : ∀ c : k, E (algebraMap k K c) = 0 := fun c => w076856 _ ⟨c, rfl⟩
  let L : K →ₗ[k] K :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, E.leibniz, hk, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def] }
  exact ⟨Derivation.mk' L fun a b => E.leibniz a b, w400209⟩

theorem w242127 (hK : w030724 k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  obtain ⟨⟨t₀, ht₀, hfd⟩, -⟩ := hK
  have w835209 : AlgebraicIndependent k ![t₀] := algebraicIndependent_iff_transcendental.2 ht₀
  have hr₀ : Set.range ![t₀] = {t₀} := by simp
  have hb₀ : IsTranscendenceBasis k ![t₀] := by
    rw [w835209.isTranscendenceBasis_iff_isAlgebraic, hr₀]
    have : Algebra.IsAlgebraic k⟮t₀⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k {t₀}) k⟮t₀⟯ K
  have w592256 : Algebra.trdeg k K = 1 := by rw [← hb₀.cardinalMk_eq_trdeg]; simp
  have hind : AlgebraicIndependent k ![t] := algebraicIndependent_iff_transcendental.2 ht
  have hb : IsTranscendenceBasis k ![t] :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [w592256]; simp)
  have halg := hb.isAlgebraic_field
  rw [show Set.range ![t] = {t} by simp] at halg
  let b := Module.finBasis k⟮t₀⟯ K
  let S : Set K := insert t₀ (Set.range b)
  have hS : Finite S := (Set.finite_range b).insert t₀ |>.to_subtype
  have htop : IntermediateField.adjoin k⟮t⟯ S = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hle : k⟮t₀⟯ ≤ (IntermediateField.adjoin k⟮t⟯ S).restrictScalars k :=
      adjoin_simple_le_iff.2 (by
        rw [IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin k⟮t⟯ S (Set.mem_insert _ _))
    rw [← b.sum_repr x]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hle (b.repr x i).2)
      (IntermediateField.subset_adjoin k⟮t⟯ S (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have w630691 : FiniteDimensional k⟮t⟯ (IntermediateField.adjoin k⟮t⟯ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ((IntermediateField.equivOfEq htop).trans
    IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

end w387988.w897473.w861345
