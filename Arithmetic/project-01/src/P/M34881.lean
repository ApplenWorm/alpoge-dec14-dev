import P.M19671
import P.M56209

set_option autoImplicit false
noncomputable section
namespace w258468.w177945
open MvPolynomial IntermediateField Set
open w803620 (ht)
open w955610 (Over w874281)

namespace w149251
variable {k K M ι τ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Algebra k M] [Fintype ι]

theorem w285828 (O : ValuationSubring K) (c : K) : w902116 O (C c : MvPolynomial τ K) = O.valuation c := by
  classical
  refine le_antisymm (Finset.sup_le fun α _ => ?_) ?_
  · rw [coeff_C]
    split_ifs <;> simp
  · by_cases c0 : c = 0
    · simp [c0]
    · have h := Finset.le_sup (f := fun α => O.valuation ((C c : MvPolynomial τ K).coeff α))
        (mem_support_iff.2 (show (C c : MvPolynomial τ K).coeff 0 ≠ 0 by rwa [coeff_zero_C]))
      rwa [coeff_zero_C] at h

theorem w816484 (g : w258468.w485410) (O : ValuationSubring K) {ν : Type} (T : Finset ν) (F : ν → MvPolynomial τ K) :
    w902116 O (∏ i ∈ T, F i) = ∏ i ∈ T, w902116 O (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, w285828, map_one]
  | insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, g, ih]

theorem v159054 (s : K →+* M) (hs : ∀ c, s (algebraMap k K c) = algebraMap k M c) {O : ValuationSubring K}
    {O' : ValuationSubring M} (h : ∀ x, s x ∈ O' ↔ x ∈ O) (y : ι → K) :
    (w915462 k y O ↔ w915462 k (s ∘ y) O') ∧ ∀ (τ τ' : Type) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) (φ : K) (n : ℕ),
      O.valuation φ * w902116 O F ≤ w902116 O G * ht y O ^ n ↔
        O'.valuation (s φ) * w902116 O' (map s F) ≤ w902116 O' (map s G) * ht (s ∘ y) O' ^ n := by
  obtain ⟨e, e1, e2, w694113, w033666⟩ := v602423 s h
  have g : ∀ (τ : Type) (F : MvPolynomial τ K), e (w902116 O F) = w902116 O' (map s F) := fun τ F => by
    unfold w902116
    rw [w033666, support_map_of_injective _ s.injective]
    simp only [coeff_map]
  have t : e (ht y O) = ht (s ∘ y) O' := by
    unfold ht w874281
    rw [w694113, w033666, map_one]
    rfl
  have p : ∀ (τ : Type) (P : MvPolynomial τ (MvPolynomial ι k)), map s (w445233 y P) = w445233 (s ∘ y) P := fun τ P => by
    have r : s.comp (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom = (aeval (s ∘ y) : MvPolynomial ι k →ₐ[k] M).toRingHom :=
      ringHom_ext (fun c => by simp [hs]) fun i => by simp
    unfold w445233
    rw [MvPolynomial.map_map, r]
  refine ⟨and_congr (forall_congr' fun c => by rw [← hs, h]) (forall₄_congr fun τ δ P _ => ?_), fun τ τ' F G φ n => ?_⟩
  · rw [← p, ← g, ← t, ← map_pow, le_antisymm_iff, le_antisymm_iff, e2, e2]
  · rw [← e1, ← g, ← g, ← t, ← map_pow, ← map_mul, ← map_mul, e2]

theorem v201174 (g : w258468.w485410) {y : ι → K} [Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K)]
    (ind : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y)) {F : MvPolynomial τ K} {δ : ℕ}
    (m : ∀ α, (v558972 k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) (h : v593690 k y δ F) :
    ∃ a : K, algebraMap K (AlgebraicClosure K) a ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) ∧ a ≠ 0 ∧
      ∀ O', w915462 k (algebraMap K (AlgebraicClosure K) ∘ y) O' →
        ∏ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, w902116 O' (map s.toRingHom F) =
          O'.valuation (algebraMap K _ a) * ht (algebraMap K (AlgebraicClosure K) ∘ y) O' ^ δ := by
  obtain ⟨c, c0, P, hP, e⟩ := h
  obtain ⟨α, hα⟩ : ∃ α, P.coeff α ≠ 0 := by
    by_contra hn
    exact not_isUnit_zero (hP.1 0 fun α => zero_dvd_iff.2 (not_not.1 fun z => hn ⟨α, z⟩))
  have n0 : aeval (algebraMap K (AlgebraicClosure K) ∘ y) (P.coeff α) ≠ 0 := fun z => hα (algebraicIndependent_iff.1 ind _ z)
  have n1 : aeval (algebraMap K (AlgebraicClosure K) ∘ y) (P.coeff α) ∈
      adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) :=
    algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩)
  have c1 : c ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) := by
    have h1 := m α
    have h2 : (v558972 k y F).coeff α = c * aeval (algebraMap K (AlgebraicClosure K) ∘ y) (P.coeff α) := by
      rw [e, coeff_C_mul, w445233, coeff_map]
      rfl
    have h3 := div_mem h1 n1
    rwa [h2, mul_div_cancel_right₀ _ n0] at h3
  have le : adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) ≤
      (IsScalarTower.toAlgHom k K (AlgebraicClosure K)).fieldRange := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, rfl⟩)
  obtain ⟨a, ha⟩ := le c1
  obtain rfl : algebraMap K (AlgebraicClosure K) a = c := ha
  refine ⟨a, c1, (map_ne_zero _).1 c0, fun O' v => ?_⟩
  rw [← w816484 g, ← finprod_eq_prod_of_fintype, ← v.2 τ δ P hP, ← w285828 (τ := τ), ← g, ← e]
  rfl

end w149251

open w149251 in
theorem w258073 (g : w258468.w485410) (w589699 : w258468.w736967) (d0 : w258468.w412568) : w258468.w114079 := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb
  have alg := tb.isAlgebraic_field
  have : Algebra.EssFiniteType k K := fg_top_iff.1 fg
  have : Algebra.EssFiniteType (adjoin k (range y)) K := Algebra.EssFiniteType.of_comp k _ _
  have : Module.Finite (adjoin k (range y)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := Fintype.ofFinite (K →ₐ[adjoin k (range y)] AlgebraicClosure K)
  have ind : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have D := fun (τ : Type) (F : MvPolynomial τ K) => d0 k K fg ι ac ne τ y tb F
  have E := w589699 k (AlgebraicClosure K) ι _ ind
  have nz : ∀ {a : K}, a ≠ 0 → algebraMap K (AlgebraicClosure K) a ≠ 0 := fun h => (map_ne_zero _).2 h
  have one : ∀ φ ≠ (0 : K), v593690 k y 0 (C φ : MvPolynomial τ K) := fun φ w425015 => by
    classical
    refine ⟨∏ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, s φ,
      Finset.prod_ne_zero_iff.2 fun s _ => (map_ne_zero s).2 w425015, 1,
      ⟨fun q hq => isUnit_of_dvd_one (by simpa using hq 0), Nat.le_zero.1 (Finset.sup_le fun α _ => ?_)⟩, ?_⟩
    · rw [coeff_one]
      split_ifs <;> simp
    · unfold v558972 w445233
      rw [map_one, mul_one, finprod_eq_prod_of_fintype, map_prod]
      exact Finset.prod_congr rfl fun s _ => map_C _ _
  refine ⟨one, fun F δ δ' hF => ?_⟩
  obtain ⟨a, a1, a0, ha⟩ := v201174 g ind (D _ F).1 hF
  refine ⟨fun G hG => ?_, fun τ' G hG hle => ?_⟩
  · obtain ⟨a', w317265, w308026, ha'⟩ := v201174 g ind (D _ G).1 hG
    obtain ⟨m, hm⟩ := (D _ (F * G)).2.1 (mul_ne_zero ((D _ F).2.2 ⟨_, hF⟩) ((D _ G).2.2 ⟨_, hG⟩))
    obtain ⟨b, w747348, w277002, hb⟩ := v201174 g ind (D _ (F * G)).1 hm
    have key := fun O' (v : w915462 k (algebraMap K (AlgebraicClosure K) ∘ y) O') =>
      v321794 ((map_ne_zero O'.valuation).2 (nz a0)) ((map_ne_zero O'.valuation).2 (nz w308026)) ((map_ne_zero O'.valuation).2 (nz w277002))
        (H := ht (algebraMap K (AlgebraicClosure K) ∘ y) O') (n := δ) (n' := δ') (m := m) (by
          rw [← hb O' v, ← ha O' v, ← ha' O' v, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun s _ => by rw [map_mul, g])
    obtain ⟨p, -, h1⟩ := E _ (div_mem w747348 (mul_mem a1 w317265)) (div_ne_zero (nz w277002) (mul_ne_zero (nz a0) (nz w308026))) (δ + δ') m
      fun O' v => by rw [map_div₀, map_mul]; exact (key O' v).1
    obtain ⟨q, -, h2⟩ := E _ (div_mem (mul_mem a1 w317265) w747348) (div_ne_zero (mul_ne_zero (nz a0) (nz w308026)) (nz w277002)) m (δ + δ')
      fun O' v => by rw [map_div₀, map_mul]; exact (key O' v).2
    obtain rfl : m = δ + δ' := by omega
    exact hm
  obtain ⟨a', w317265, w308026, ha'⟩ := v201174 g ind (D _ G).1 hG
  obtain ⟨φ, w425015, hφ⟩ := hle
  obtain ⟨b, w747348, w277002, hb⟩ := v201174 g ind (D τ (C φ)).1 (one φ w425015)
  have fix : ∀ (s : K →ₐ[adjoin k (range y)] AlgebraicClosure K) (x : adjoin k (range y)),
      s.toRingHom x = algebraMap K (AlgebraicClosure K) x := fun s x =>
    (s.commutes x).trans (IsScalarTower.algebraMap_apply _ K _ x)
  have sk : ∀ (s : K →ₐ[adjoin k (range y)] AlgebraicClosure K) c,
      s.toRingHom (algebraMap k K c) = algebraMap k (AlgebraicClosure K) c := fun s c =>
    (fix s ⟨_, IntermediateField.algebraMap_mem _ c⟩).trans (IsScalarTower.algebraMap_apply k K _ c).symm
  have w419095 : ∀ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K,
      s.toRingHom ∘ y = algebraMap K (AlgebraicClosure K) ∘ y := fun s =>
    _root_.funext fun i => fix s ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have key := fun O' (v : w915462 k (algebraMap K (AlgebraicClosure K) ∘ y) O') =>
    v113116 (p := fun s : K →ₐ[adjoin k (range y)] AlgebraicClosure K => O'.valuation (s.toRingHom φ))
      (b := O'.valuation (algebraMap K _ b)) (H := ht (algebraMap K (AlgebraicClosure K) ∘ y) O') ((map_ne_zero O'.valuation).2 (nz w308026))
      (zero_lt_one.trans_le (le_max_left _ _)).ne' (fun s => by
        obtain ⟨t1, t2⟩ := v159054 s.toRingHom (sk s) (O := O'.comap s.toRingHom) (O' := O') (fun _ => Iff.rfl) y
        have h1 := (t2 _ _ F G φ 0).1 (hφ _ (t1.2 (by rw [w419095]; exact v)))
        rwa [pow_zero, mul_one] at h1) (by
        have h1 := hb O' v
        rw [pow_zero, mul_one] at h1
        rw [← h1]
        exact Finset.prod_congr rfl fun s _ => by rw [map_C, w285828]) (ha O' v) (ha' O' v)
  obtain ⟨p, -, h1⟩ := E _ (div_mem (mul_mem w747348 a1) w317265) (div_ne_zero (mul_ne_zero (nz w277002) (nz a0)) (nz w308026)) δ' δ
    fun O' v => by rw [map_div₀, map_mul]; exact (key O' v).1
  have le : δ ≤ δ' := by omega
  refine ⟨le, b * a / a' / φ, div_ne_zero (div_ne_zero (mul_ne_zero w277002 a0) w308026) w425015, fun O v => ?_⟩
  obtain ⟨O', hO⟩ := w149251.ext (algebraMap K (AlgebraicClosure K)) O
  obtain ⟨t1, t2⟩ := v159054 (algebraMap K (AlgebraicClosure K)) (fun c => (IsScalarTower.algebraMap_apply k K _ c).symm) hO y
  rw [t2]
  simp only [map_div₀, map_mul]
  exact (key O' (t1.1 v)).2 le (IsScalarTower.toAlgHom _ K _) ((map_ne_zero O'.valuation).2 (nz w425015))

end w258468.w177945
