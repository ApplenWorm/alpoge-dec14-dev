module

public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w549705

variable {K : Type} [Field K]

theorem w245586 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (x y : A) (p : K[X][X]) :
    g (aevalAeval x y p) = aevalAeval (g x) (g y) p := by
  have h := (aevalAevalEquiv K B).apply_symm_apply (g.comp (aevalAeval x y))
  rw [← AlgHom.comp_apply, ← h]
  simp

theorem w299787 {A : Type} [CommRing A] [Algebra K A] (x y : A) (p : K[X][X]) :
    p.eval₂ (aeval x).toRingHom y = aevalAeval x y p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [eval₂_add, hp, hr, map_add]
  | monomial n a _ => simp [eval₂_mul, eval₂_pow]

theorem w378083 {z : RatFunc K} {a : K}
    (h : z ^ 3 = algebraMap K (RatFunc K) a) : ∃ r : K, z = algebraMap K (RatFunc K) r := by
  have hz : IsIntegral K[X] z :=
    ⟨X ^ 3 - C (C a), monic_X_pow_sub_C _ (by norm_num), by simp [h, RatFunc.algebraMap_C]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have hp : p ^ 3 = C a := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h
  have hd : p.natDegree = 0 := by
    have := congrArg natDegree hp
    rw [natDegree_pow, natDegree_C] at this
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

def w778835 (c : K) : RatFunc K := algebraMap K[X] (RatFunc K) (C c * X ^ 3)

theorem w699254 (c : K) : w778835 c = algebraMap K (RatFunc K) c * RatFunc.X ^ 3 := by
  simp [w778835, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

theorem w836601 {c : K} (hc : c ≠ 0) : ¬∃ a, w778835 c = RatFunc.C a := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f => f.num.natDegree) ha
  simp only [w778835, RatFunc.num_algebraMap, RatFunc.num_C, natDegree_C] at this
  rw [natDegree_C_mul_X_pow 3 c hc] at this
  omega

theorem w887165 {c : K} (hc : c ≠ 0) :
    Function.Injective (aeval (w778835 c) : K[X] →ₐ[K] RatFunc K) :=
  transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C _ (w836601 hc))

def subst {c : K} (hc : c ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (w778835 c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (w887165 hc))

theorem w772353 {c : K} (hc : c ≠ 0) (p : K[X]) :
    subst hc (algebraMap K[X] (RatFunc K) p) = aeval (w778835 c) p := by
  rw [subst, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one,
    div_one]

abbrev w149665 (R : K[X][X]) : (RatFunc K)[X] := R.map (algebraMap K[X] (RatFunc K))

theorem w216323 {R : K[X][X]} (hm : R.Monic) (hi : Irreducible R) :
    Irreducible (w149665 R) :=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hi

theorem w885139 {R : K[X][X]} {c : K} (hc : c ≠ 0) {q : K[X]}
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    (w149665 R).eval₂ (subst hc : RatFunc K →+* RatFunc K)
      (algebraMap K[X] (RatFunc K) q) = 0 := by
  have hcomp : ((subst hc : RatFunc K →+* RatFunc K).comp (algebraMap K[X] (RatFunc K))) =
      (aeval (w778835 c)).toRingHom := by
    exact RingHom.ext fun p => w772353 hc p
  rw [eval₂_map, hcomp, w299787]
  have := w245586 (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (C c * X ^ 3) q R
  rw [h, map_zero] at this
  simpa [w778835] using this.symm

variable {R : K[X][X]} {c : K} {q : K[X]}

def w631281 (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    AdjoinRoot (w149665 R) →ₐ[K] RatFunc K :=
  AdjoinRoot.liftAlgHom (w149665 R) (subst hc) (algebraMap K[X] (RatFunc K) q) (w885139 hc h)

theorem w435097 (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    w631281 hc h (AdjoinRoot.of (w149665 R) RatFunc.X) = w778835 c := by
  rw [w631281, AdjoinRoot.liftAlgHom_of, ← RatFunc.algebraMap_X, w772353, aeval_X]

theorem w684648 (hc : c ≠ 0) : Module.finrank K⟮w778835 c⟯ (RatFunc K) = 3 := by
  rw [RatFunc.finrank_eq_max_natDegree, w778835, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X_pow 3 c hc, natDegree_one]
  rfl

theorem w867341 (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) (hc : c ≠ 0)
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    algebraMap K[X] (RatFunc K) q ∉ K⟮w778835 c⟯ := by
  intro hq
  have hle : K⟮w778835 c⟯ ≤ (subst hc).fieldRange := by
    rw [adjoin_simple_le_iff]
    refine ⟨RatFunc.X, ?_⟩
    rw [← RatFunc.algebraMap_X]
    exact (w772353 hc X).trans (aeval_X _)
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp (hle hq)
  have h0 := w885139 hc h
  rw [← hg] at h0
  have w918091 : (subst hc : RatFunc K →+* RatFunc K) ((w149665 R).eval g) = 0 := by
    rw [← eval₂_at_apply]; exact h0
  have w432456 : (w149665 R).IsRoot g :=
    (map_eq_zero_iff _ (subst hc : RatFunc K →+* RatFunc K).injective).mp w918091
  have hirr := w216323 hm hi
  have h1 := degree_eq_one_of_irreducible_of_root hirr w432456
  rw [degree_eq_natDegree hirr.ne_zero, hm.natDegree_map] at h1
  norm_cast at h1
  omega

theorem w486464 (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree)
    (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) : Function.Surjective (w631281 hc h) := by
  have : Fact (Irreducible (w149665 R)) := ⟨w216323 hm hi⟩
  set F := K⟮w778835 c⟯
  set Q := algebraMap K[X] (RatFunc K) q
  have hfin : Module.finrank F (RatFunc K) = 3 := w684648 hc
  have : FiniteDimensional F (RatFunc K) := Module.finite_of_finrank_pos (by omega)
  have hdvd : Module.finrank F F⟮Q⟯ ∣ 3 :=
    hfin ▸ ⟨_, (Module.finrank_mul_finrank F F⟮Q⟯ (RatFunc K)).symm⟩
  have w713276 : Module.finrank F F⟮Q⟯ ≠ 1 := by
    rw [ne_eq, IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
    rintro ⟨y, hy⟩
    refine w867341 hm hi hd hc h ?_
    rw [show algebraMap K[X] (RatFunc K) q = Q from rfl, ← hy]
    exact y.2
  have h3 : Module.finrank F F⟮Q⟯ = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left w713276
  have htop : F⟮Q⟯ = ⊤ := eq_of_le_of_finrank_eq le_top (by rw [h3, finrank_top', hfin])
  have hF : F ≤ (w631281 hc h).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨_, w435097 hc h⟩
  have hle : (F⟮Q⟯).restrictScalars K ≤ (w631281 hc h).fieldRange := by
    rw [restrictScalars_adjoin, adjoin_le_iff]
    refine Set.union_subset (fun y hy => hF hy) ?_
    rw [Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root _, by simp [w631281, Q]⟩
  intro y
  have hy : y ∈ (F⟮Q⟯).restrictScalars K := by
    rw [mem_restrictScalars, htop]
    trivial
  exact AlgHom.mem_fieldRange.mp (hle hy)

theorem w220709 (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) {c' : K}
    {q' : K[X]} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0)
    (h' : aevalAeval (C c' * X ^ 3) q' R = 0) : ∃ r : K, c = c' * r ^ 3 := by
  have : Fact (Irreducible (w149665 R)) := ⟨w216323 hm hi⟩
  obtain ⟨e, he⟩ := w486464 hm hi hd hc' h' RatFunc.X
  have h1 : algebraMap K (AdjoinRoot (w149665 R)) c' * e ^ 3 =
      AdjoinRoot.of (w149665 R) RatFunc.X := by
    apply (w631281 hc' h' : AdjoinRoot (w149665 R) →+* RatFunc K).injective
    simp only [RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes, he, w435097, w699254]
  have h2 := congrArg (w631281 hc h) h1
  rw [map_mul, map_pow, AlgHom.commutes, w435097, w699254] at h2
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have w120835 : algebraMap K (RatFunc K) c' ≠ 0 := by simpa using hc'
  have hw : (w631281 hc h e / RatFunc.X) ^ 3 = algebraMap K (RatFunc K) (c / c') := by
    rw [div_pow, map_div₀, div_eq_div_iff (pow_ne_zero 3 hX) w120835, mul_comm, h2]
  obtain ⟨r, hr⟩ := w378083 hw
  have h3 : algebraMap K (RatFunc K) (r ^ 3) = algebraMap K (RatFunc K) (c / c') := by
    rw [map_pow, ← hr, hw]
  have h4 := (algebraMap K (RatFunc K)).injective h3
  refine ⟨r, ?_⟩
  rw [h4]
  field_simp

end w549705

theorem w684400 : w549705 := fun _ _ _ _ _ hm hi hd hc hc' h h' =>
  w549705.w220709 hm hi hd hc hc' h h'

end w439130.v648205.w308999
