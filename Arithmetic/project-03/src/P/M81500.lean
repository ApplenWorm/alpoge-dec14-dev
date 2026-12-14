module
public import P.M82448

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def w085742 (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def w962523 : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def v942309 : Subring K := (integralClosure (η.w962523 l) K).toSubring

theorem w584839 {u : K} : u ∈ η.v942309 l ↔ IsIntegral (η.w962523 l) u := Iff.rfl

private theorem w557095 {Q : F[X]} :
    w085742 l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, w085742, Valuation.mem_integer_iff]

variable (η l) in
private def w778371 : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem w108448 : η.w962523 l = (w778371 η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [w778371]⟩
    · rintro _ rfl
      exact ⟨X, by simp [w778371]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [w778371, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def v245830 : (l.valuation F).integer[X] →+* η.w962523 l :=
  (w778371 η l).codRestrict _ fun p => w108448 (η := η) ▸ ⟨p, rfl⟩

private theorem w163762 : Function.Surjective (v245830 η l) := by
  rintro ⟨u, hu⟩
  rw [w108448] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem w643219 :
    (algebraMap (η.w962523 l) K).comp (v245830 η l) = w778371 η l := rfl

omit [NumberField F] in
private theorem w906233 (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem w069634 {u : K} : u ∈ η.w962523 l ↔ ∃ Q : F[X], w085742 l Q ∧ aeval η.T Q = u := by
  rw [w108448]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, w557095.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (w557095.1 hQ)
    exact ⟨p, rfl⟩

theorem w228344 {u : K} : u ∈ η.v942309 l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, w085742 l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, w000881⟩
    have hl : p ∈ lifts (v245830 η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => w163762 _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact w557095.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [w906233, eval₂_map, ← w000881, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (w557095.1 (hc n))
    obtain ⟨q, w681560, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (v245830 η l), hq.map _, ?_⟩
    rw [eval₂_map, w643219, ← h0, w906233, ← w681560, eval₂_map]
    rfl

private theorem w702386 : η.w962523 l ≤ η.v942309 l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.w962523 l))

theorem w708562 {Q : F[X]} (hQ : w085742 l Q) : aeval η.T Q ∈ η.v942309 l :=
  w702386 (w069634.2 ⟨Q, hQ, rfl⟩)

theorem w613927 {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.v942309 l) :
    c • u ∈ η.v942309 l := by
  rw [Algebra.smul_def]
  exact mul_mem (w702386 (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem w952630 : η.w962523 l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem w898549 {a : K} (ha : a ∈ η.w962523 l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem w815816 (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem w205679 {u : K} (hu : u ∈ η.v942309 l) : η.v024771 u := by
  obtain ⟨p, hp, w000881⟩ := hu
  exact ⟨p.map (Subring.inclusion w952630), hp.map _, by rw [eval₂_map]; exact w000881⟩

theorem w732348 {Q : F[X]} (h : aeval η.T Q ∈ η.v942309 l) : w085742 l Q := by
  have w000881 (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := w228344.1 h
  have w432456 : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [w000881, ← w906233, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (w557095.1 (hc n))
  obtain ⟨q, w681560, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← w432456, ← w681560, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem w852257 {u : K} (hu : u ∈ η.v942309 l) : w085742 l (η.w021049 u) := by
  refine w732348 (η := η) ?_
  have h : IsIntegral (η.w962523 l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    w083284 _ (fun _ ha => w898549 ha) hu
  rwa [(w205679 hu).w412264, w815816] at h

theorem w896921 {u : K} (hu : u ∈ η.v942309 l) (j : ℕ) :
    w085742 l ((η.v167555 u).coeff j) := by
  refine w732348 (η := η) ?_
  have h : IsIntegral (η.w962523 l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    w554197 _ (fun _ ha => w898549 ha) hu j
  rwa [← (w205679 hu).w895572, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    w815816] at h

end Frame

end w439130.w250134
