import Mathlib

set_option autoImplicit false
namespace w675311.B.w983214
theorem v509008 {R F : Type} [CommRing R] [Field F] [Algebra R F] (O : ValuationSubring F) (h : ∀ r, algebraMap R F r ∈ O) {c : F} (i : IsIntegral R c) : c ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (i.map_of_comp_eq (T := O) ((algebraMap R F).codRestrict O h) (RingHom.id F) rfl)
  exact y.2
variable (R : Type) {K Ω : Type} [CommRing R] [Field K] [Field Ω] [Algebra R K] [Algebra K Ω]
def w859874 (O : ValuationSubring K) : Prop := IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : R, O.valuation (algebraMap R K v) = 1 ∧ z * algebraMap R K v = algebraMap R K u
variable {R}
theorem w859874.v121055 {O : ValuationSubring K} (h : w859874 R O) (r : R) : algebraMap R K r ∈ O := (h.2 _).2 ⟨r, 1, by simp, by simp⟩
theorem int (O : ValuationSubring K) {c : Ω} (h : ∀ V : ValuationSubring Ω, algebraMap K Ω '' O ⊆ V → c ∈ V) (n : ℕ) : (minpoly K c).coeff n ∈ O := by
  have i : c ∈ (integralClosure (Subring.closure (algebraMap K Ω '' O)) Ω).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 V.2
  have j : IsIntegral O c := isIntegral_trans (A := integralClosure O Ω) c (IsIntegral.map_of_comp_eq (T := integralClosure O Ω) (Subring.inclusion
    (Subring.closure_le (t := (integralClosure O Ω).toSubring).2 (Set.image_subset_iff.2 fun a m => isIntegral_algebraMap (R := O) (x := ⟨a, m⟩)))) (RingHom.id Ω) rfl i)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K j, Polynomial.coeff_map]
  exact Subtype.prop _
variable [IsDomain R] [IsNoetherianRing R] [IsFractionRing R K]
omit [IsDomain R] in
theorem fin {g : R} (w586492 : g ≠ 0) : {O : ValuationSubring K | w859874 R O ∧ O.valuation (algebraMap R K g) ≠ 1}.Finite := by
  let P := fun O : {O : ValuationSubring K | w859874 R O ∧ O.valuation (algebraMap R K g) ≠ 1} => (IsLocalRing.maximalIdeal O.1).comap ((algebraMap R K).codRestrict O.1 O.2.1.v121055)
  have m : ∀ O x, x ∈ P O ↔ O.1.valuation (algebraMap R K x) ≠ 1 := fun O x => (IsLocalRing.mem_maximalIdeal _).trans (not_congr (O.1.valuation_eq_one_iff _))
  have := (Ideal.finite_minimalPrimes_of_isNoetherianRing R (.span {g})).to_subtype
  refine Finite.of_injective (β := (Ideal.span {g}).minimalPrimes) (fun O => ⟨P O, ⟨inferInstance, (Ideal.span_singleton_le_iff_mem _).2 ((m O g).2 O.2.2)⟩, fun Q q le x hx => ?_⟩) fun O O' e => ?_
  · have := O.2.1.1
    obtain ⟨n, hn⟩ : (⟨_, O.2.1.v121055 x⟩ : O.1) ∈ (Ideal.span {(⟨_, O.2.1.v121055 g⟩ : O.1)}).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      exact fun {J} j => (IsLocalRing.eq_maximalIdeal (j.2.isMaximal fun z => (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 w586492
        (congrArg Subtype.val (z.le (j.1 (Ideal.mem_span_singleton_self _)))))).ge hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hn
    obtain ⟨u, v, v1, e⟩ := (O.2.1.2 y).1 y.2
    have : x ^ n * v = g * u := IsFractionRing.injective R K (by
      rw [map_mul, map_mul, map_pow, ← e, ← mul_assoc]
      exact congrArg (· * _) (congrArg Subtype.val hy))
    exact q.1.mem_of_pow_mem n ((q.1.mem_or_mem (this ▸ Q.mul_mem_right u (q.2 (Ideal.mem_span_singleton_self g)))).resolve_right fun w => (m O v).1 (le w) v1)
  · have e : P O = P O' := congrArg Subtype.val e
    refine Subtype.ext (ValuationSubring.ext _ _ fun z => (O.2.1.2 z).trans (Iff.trans (exists₂_congr fun u v => and_congr_left' (not_iff_not.1 ?_)) (O'.2.1.2 z).symm))
    exact (m O v).symm.trans (e ▸ m O' v)
theorem w769232 [Algebra R Ω] [IsScalarTower R K Ω] [Algebra.IsAlgebraic K Ω] {Φ : Type} (φ₀ : Φ) (T : Φ → Set Ω) (w085608 : (T φ₀).Finite) (w870350 : ∀ q : K, (∀ O, w859874 R O → q ∈ O) → q ∈ (algebraMap R K).range)
    (w362200 : ∀ S : Set Ω, (∀ O : ValuationSubring Ω, S ⊆ O → ∃ i, T i ⊆ O) → ∃ s : Finset Φ, ∀ O : ValuationSubring Ω, S ⊆ O → ∃ i ∈ s, T i ⊆ O)
    (sec : ∀ O : ValuationSubring Ω, w859874 R (O.comap (algebraMap K Ω)) → (∀ a, algebraMap K Ω a ∈ O) ∨ ∃ i, T i ⊆ O) :
    ∃ F : Set Φ, F.Finite ∧ ∀ c, (∀ O : ValuationSubring Ω, ∀ φ ∈ F, (∀ r, algebraMap R Ω r ∈ O) → T φ ⊆ O → c ∈ O) → IsIntegral R c := by
  have : Algebra.IsAlgebraic R Ω := (IsFractionRing.comap_isAlgebraic_iff (K := K)).2 inferInstance
  obtain ⟨g, w586492, hg⟩ := Algebra.IsAlgebraic.exists_integral_multiples R w085608.toFinset
  have w582664 : ∀ O : ValuationSubring K, w859874 R O → ∀ V : ValuationSubring Ω, algebraMap K Ω '' O ⊆ V → ∀ r, algebraMap R Ω r ∈ V := fun O l V s r => s ⟨_, l.v121055 r, (IsScalarTower.algebraMap_apply R K Ω r).symm⟩
  have z : ∀ V : ValuationSubring Ω, (∀ r, algebraMap R Ω r ∈ V) → algebraMap K Ω (algebraMap R K g)⁻¹ ∈ V → T φ₀ ⊆ V := fun V a b t m => by
    have := mul_mem b (v509008 V a (hg t (w085608.mem_toFinset.2 m)))
    rwa [Algebra.smul_def, IsScalarTower.algebraMap_apply R K Ω, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 w586492), map_one, one_mul] at this
  choose! s hs using fun (O : ValuationSubring K) (l : w859874 R O) => w362200 (algebraMap K Ω '' O) fun V u => by
    have := l.1
    refine Or.elim ?_ (fun a : ∀ a, algebraMap K Ω a ∈ V => ⟨φ₀, z V (w582664 O l V u) (a _)⟩) id
    rcases O.eq_self_or_eq_top_of_le (B := V.comap (algebraMap K Ω)) (fun a m => u ⟨a, m, rfl⟩) with e | e
    · exact sec V (e ▸ l)
    · exact .inl fun a => e.ge (ValuationSubring.mem_top a)
  refine ⟨_, ((fin (K := K) w586492).biUnion fun O _ => (s O).finite_toSet).insert φ₀, fun c h => ?_⟩
  have i := (Algebra.IsAlgebraic.isAlgebraic (R := K) c).isIntegral
  refine .of_aeval_monic_of_isIntegral_coeff ((minpoly.monic i).map (algebraMap K Ω)) (by simpa using (minpoly.natDegree_pos i).ne') (by simpa using isIntegral_zero) fun n => ?_
  obtain ⟨r, e⟩ := w870350 _ fun O l => int O (fun V u => by
    by_cases q : O.valuation (algebraMap R K g) = 1
    · exact h V φ₀ (.inl rfl) (w582664 O l V u) (z V (w582664 O l V u) (u ⟨_, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, q, inv_one]), rfl⟩))
    · obtain ⟨φ, a, b⟩ := hs O l V u
      exact h V φ (.inr (Set.mem_biUnion (show O ∈ {O | _ ∧ _} from ⟨l, q⟩) a)) (w582664 O l V u) b) n
  rw [Polynomial.coeff_map, ← e, ← IsScalarTower.algebraMap_apply]
  exact isIntegral_algebraMap
theorem w646030 {E : Type} [Field E] [IsAlgClosed E] [Algebra E Ω] (B : Subalgebra E Ω) (fg : B.FG) : Nonempty (B →ₐ[E] E) := by
  have := (Subalgebra.fg_iff_finiteType B).1 fg
  obtain ⟨m, _⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing E (B ⧸ m)
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId E (B ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ E m)⟩
theorem v500975 [CharZero Ω] [IsAlgClosed Ω] (F E : IntermediateField ℚ Ω) (h : ∀ z, z ∈ E ↔ IsAlgebraic F z) : IsAlgClosed E := by
  obtain rfl : E = (algebraicClosure F Ω).restrictScalars ℚ := IntermediateField.ext fun z => (h z).trans mem_algebraicClosure_iff.symm
  exact (algebraicClosure.isAlgClosure F Ω).isAlgClosed
end w675311.B.w983214
