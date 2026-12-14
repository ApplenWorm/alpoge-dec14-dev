module
public import P.M32748

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial w387988.w897473 IntermediateField

namespace w067028

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def v341367 (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem w575176 (p : k[X]) : algebraMap k⟮t⟯ K (v341367 t p) = aeval t p := by
  rw [v341367, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem w743900 (P : k[X][X]) :
    aeval y (P.map (v341367 t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext w575176

theorem w188425 (ht : Transcendental k t) : Function.Injective (v341367 (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [w575176, w575176] at this
  exact (transcendental_iff_injective.mp ht) this

theorem w765690 (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem v245173 (hM : w887255 G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem w477668 (hM : w887255 G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem v221275 (hM : w887255 G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := v245173 hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    w477668 hM, IntermediateField.finrank_top']

theorem w745193 (hM : w887255 G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := v245173 hM
  have hinj := w188425 hM.transcendental
  have h1 : aeval y (P.map (v341367 t)) = 0 := by rw [w743900]; exact h0
  by_contra w713276
  have hne' : P.map (v341367 t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr w713276
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [v221275 hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem w374898 (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (v341367 t) = C (v341367 t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, w575176, w575176, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem w440434 (hM : w887255 G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := v245173 hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := w188425 hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [w477668 hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := v221275 hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := w374898 (p %ₘ minpoly k⟮t⟯ y)
  have hb' : v341367 t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← v221275 hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← w743900, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      w575176]
    rfl

theorem w439489 (hM : w887255 G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := v245173 hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := w188425 hM.transcendental
  set c := (G.map (v341367 t)).leadingCoeff with hc
  have hG : G.map (v341367 t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [w743900]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, v221275 hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (v341367 t)) (by rw [w743900]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := w374898 (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (v341367 t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def w475112 (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem w907348 (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (w475112 μ P b r).map (mapRingHom f) = w475112 (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [w475112, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def w774583 (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem w431819 (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    w774583 (P.map (mapRingHom f)) (b.map f) j i i₀ = f (w774583 P b j i i₀) := by
  simp only [w774583, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem w038828 (c : R) (b : R[X]) (j i i₀ : ℕ) : w774583 (C (C c * b)) b j i i₀ = 0 := by
  simp only [w774583, coeff_C]
  split_ifs <;> simp
  ring

def w012593 {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem w423787 {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (w012593 c).map (mapRingHom f) = w012593 (fun p => f (c p)) := by
  simp [w012593, Polynomial.map_sum]

theorem w087849 {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    w012593 (w029893 n G) = G := by
  ext j i
  have w220495 : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (w029893 n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, w029893]
      split_ifs with h1 <;> simp_all
    · have w713276 : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [w713276, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [w012593, finsetSum_coeff, w220495]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ w713276
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) w713276
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def w270035 [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem w323432 [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ w270035 P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem w902157 [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ w270035 P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem v768555 (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem w826547 (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  v768555 (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := v768555 f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem w788109 [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section w073423
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def w657352 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem w803969 {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : w657352 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (w657352 (A := A) S) R] (h : IsUnit (algebraMap A k (w657352 S)))
include hS

theorem v503235 : Function.Injective (IsLocalization.Away.lift (w657352 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (w803969 hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem w474452 {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (w657352 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ w657352 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (w657352 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem w982530 {u : R} (hu : IsLocalization.Away.lift (w657352 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, w573381, hvu⟩ := w474452 S R h hu
  rwa [← v503235 S hS R h hvu]

end w073423

theorem w974431 {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (w475112 μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [w475112, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem w641256 {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, w774583 P b j i b.natDegree ≠ 0 := by
  by_contra w264725
  push Not at w264725
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := w264725 j i
  rw [w774583, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end w067028

open w067028 in
theorem w990111 : w067028 := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, w183303, w488256⟩ : ∃ x : K, IsAlgebraic (w286863 ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, v245173 hM⟩, hcon⟩
  obtain ⟨μ, hμ0, w313846⟩ := w183303
  obtain ⟨P, b, w055743, hPdeg, hPx⟩ := w440434 hM x
  obtain ⟨E, Q, w076856, w089491⟩ := w439489 hM (H := w475112 μ P b μ.natDegree)
    (by rw [w974431 μ P b le_rfl hPx, w313846, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply w488256 c
    have hb' := w765690 hM.transcendental w055743
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := w641256 w055743 hPb
  set G₀ := w005213 ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (w286863 ℘) := w270035 P ∪ w270035 (C b) ∪ w270035 (C μ) ∪ w270035 (C E) ∪
    w270035 Q ∪ {w774583 P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with w457018
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [w457018, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact w902157 h
      | (subst h; assumption)
  have w029106 := w803969 (A := w827966 n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (w657352 (A := w827966 n ⧸ ℘) S)
  refine ⟨f, fun w118404 => w029106 ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr w118404
  have w616759 : IsUnit (algebraMap (w827966 n ⧸ ℘) (w286863 ℘) (w657352 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr w029106).isUnit
  have w337739 := v503235 S hS (Localization.Away (w657352 (A := w827966 n ⧸ ℘) S)) w616759
  have hrange := fun {z : w286863 ℘} (hz : z ∈ S) =>
    w474452 S (Localization.Away (w657352 (A := w827966 n ⧸ ℘) S)) w616759 hz
  have hU := fun {u : Localization.Away (w657352 (A := w827966 n ⧸ ℘) S)} (hu : _ ∈ S) =>
    w982530 S hS (Localization.Away (w657352 (A := w827966 n ⧸ ℘) S)) w616759 (u := u) hu
  have w479516 := IsLocalization.Away.lift_eq (S := Localization.Away (w657352 (A := w827966 n ⧸ ℘) S))
    (w657352 S) w616759
  set ι := IsLocalization.Away.lift (S := Localization.Away (w657352 (A := w827966 n ⧸ ℘) S))
    (w657352 S) w616759
  have w367731 : ∀ T : (w286863 ℘)[X][X], w270035 T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (w323432 h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (w286863 ℘)[X], w270035 (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using w367731 (C p) hp 0 i
  have w877470 : w270035 P ⊆ S := fun z hz => by simp [w457018, hz]
  have w446536 : w270035 (C b) ⊆ S := fun z hz => by simp [w457018, hz]
  have w386411 : w270035 (C μ) ⊆ S := fun z hz => by simp [w457018, hz]
  have w853540 : w270035 (C E) ⊆ S := fun z hz => by simp [w457018, hz]
  have w848190 : w270035 Q ⊆ S := fun z hz => by simp [w457018, hz]
  obtain ⟨P', hP'⟩ := w826547 ι P (w367731 P w877470)
  obtain ⟨Q', hQ'⟩ := w826547 ι Q (w367731 Q w848190)
  obtain ⟨b', hb'⟩ := v768555 ι b (hr1 b w446536)
  obtain ⟨μ', hμ'⟩ := v768555 ι μ (hr1 μ w386411)
  obtain ⟨E', w745764⟩ := v768555 ι E (hr1 E w853540)
  obtain ⟨G', w653023⟩ : ∃ G' : (Localization.Away (w657352 (A := w827966 n ⧸ ℘) S))[X][X],
      G' = w012593 (fun p => algebraMap (w827966 n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [w653023, w423787, hG₀, w005213, w012593]
    simp only [w479516]
  have w536266 : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ w337739)
  have w759487 : C E' * w475112 μ' P' b' μ.natDegree = G' * Q' := by
    apply w536266
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, w907348, coe_mapRingHom, w745764, hμ', hP', hb', hG', hQ',
      w089491]
  have hUp : ∀ (p' : (Localization.Away (w657352 (A := w827966 n ⧸ ℘) S))[X]) (p : (w286863 ℘)[X]),
      p'.map ι = p → p ≠ 0 → w270035 (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := w323432 (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have w041411 := hUp E' E w745764 w076856 w853540
  have w105713 := hUp b' b hb' w055743 w446536
  have hμU := hUp μ' μ hμ' hμ0 w386411
  have w616946 : IsUnit (w774583 P' b' j i b.natDegree) := by
    apply hU
    rw [← w431819, hP', hb']
    simp [w457018]
  have w502133 : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [w457018]
  intro F _ _ K' _ _ G t' y' w459568 hM' w795580 w598901
  let φ : w827966 n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (w029893 n G)).toRingHom (fun p hp => w598901.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (w029893 n G) p := fun p => rfl
  have w285404 : IsUnit (φ (w657352 S)) := by
    rw [← hf, hφ]
    exact w598901.2.isUnit
  have w920820 := IsLocalization.Away.lift_eq (S := Localization.Away (w657352 (A := w827966 n ⧸ ℘) S))
    (w657352 S) w285404
  set ψ := IsLocalization.Away.lift (S := Localization.Away (w657352 (A := w827966 n ⧸ ℘) S))
    (w657352 S) w285404
  have w953530 : G'.map (mapRingHom ψ) = G := by
    rw [w653023, w423787]
    conv_rhs => rw [← w087849 (G := G) w795580]
    congr 1
    funext p
    rw [w920820, hφ, MvPolynomial.aeval_X]
  have w779249 : G.coeff d ≠ 0 := by
    intro h0
    apply (w502133.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, w953530, h0, coeff_zero]
  have w639992 : C (E'.map ψ) * w475112 (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) w759487
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, w907348, w953530, coe_mapRingHom] at this
  have w624925 := w788109 ψ w041411
  have w165211 := w788109 ψ w105713
  have w189412 := w788109 ψ hμU
  have w000881 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') w639992
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at w000881
  have hbt := w765690 hM'.transcendental w165211
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have w047508 : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective w337739])
  rw [w974431 _ _ _ w047508 hx'] at w000881
  have w432456 : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp w000881 with h | h
    · exact absurd h (w765690 hM'.transcendental w624925)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := w459568.2 x' ⟨μ'.map ψ, w189412, w432456⟩
  have w579418 : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply w745193 hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ w337739)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero w779249
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (w616946.map ψ).ne_zero
  rw [← w431819, sub_eq_zero.mp w579418, w038828]

end w439130.w843312
