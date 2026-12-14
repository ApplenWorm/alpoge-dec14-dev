import P.M98518

noncomputable section
namespace w439130.D
open Polynomial

variable {K : Type} [Field K]

def w169362 (d : ℕ) (c : K[X]) : w387038 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem w702048 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem w968314 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact w702048 m

theorem w204638 {F : w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← w702048]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem w433204 (m : Fin 2 →₀ ℕ) (c : K) : w940678 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [w940678, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem w163648 (F : w387038 K) : w940678 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [w940678, map_sum]
  exact Finset.sum_congr rfl fun m _ => w433204 m _

theorem w216737 (F F' : w387038 K) : w940678 (F * F') = w940678 F * w940678 F' := map_mul _ _ _

theorem w712105 (d : ℕ) (c : K[X]) : (w169362 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [w968314]; simp at hj ⊢; omega

theorem w749815 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : w940678 (w169362 d c) = c := by
  have e : w940678 (w169362 d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [w169362, w940678, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w940678 _ = _
    rw [w433204]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem w588331 {F : w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) : (w940678 F).natDegree ≤ d := by
  rw [w163648]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := w204638 hF hm; omega

theorem w623331 {F : w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (w940678 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [w163648, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := w204638 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem w854919 {F : w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) (w254759 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (w940678 F).natDegree = d :=
  le_antisymm (w588331 hF) (le_natDegree_of_ne_zero (by rwa [w623331 hF]))

def w631281 : K[X] →+* FractionRing (w387038 K) :=
  eval₂RingHom ((algebraMap (w387038 K) (FractionRing (w387038 K))).comp MvPolynomial.C)
    (algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 1) /
      algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0))

theorem w087538 : algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (w387038 K) (FractionRing (w387038 K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem w265733 {F : w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (w387038 K) (FractionRing (w387038 K)) F =
      algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0) ^ d * w631281 (w940678 F) := by
  have hx := (w087538 : algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [w163648, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := w204638 hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [w631281, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem w252171 {F F' : w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : w940678 F = w940678 F') : F = F' :=
  IsFractionRing.injective (w387038 K) (FractionRing (w387038 K)) (by
    rw [w265733 hF, w265733 hF', h])

theorem w067331 {D : w387038 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ w940678 D) :
    w169362 h.natDegree h ∣ D := by
  by_cases h0 : w940678 D = 0
  · have : D = 0 := w252171 hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [w940678])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have w532320 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have w767044 : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have w795580 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul w767044 w532320, ← hk]; exact w588331 hD
  refine ⟨w169362 (δ - h.natDegree) k, w252171 hD ?_ ?_⟩
  · have := (w712105 h.natDegree h).mul (w712105 (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [w216737, w749815 le_rfl, w749815 (by omega), hk]

theorem w202049 {h : K[X]} (h0 : h ≠ 0) : (w169362 h.natDegree h).totalDegree = h.natDegree :=
  (w712105 _ _).totalDegree fun e => h0 (by
    have := w749815 (c := h) le_rfl; rw [e] at this; rw [← this]; simp [w940678])

theorem w401135 (G : (w387038 K)[X]) (i : ℕ) : (w308761 G).coeff i = w940678 (G.coeff i) := by
  simp [w308761, w940678]

theorem w284608 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : (w308761 G).Monic := hG.monic.map _

theorem w476420 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : (w308761 G).natDegree = N := by
  rw [w308761, hG.monic.natDegree_map, hG.deg]

theorem w695614 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    ((w308761 G).map w631281).scaleRoots (algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (w387038 K) (FractionRing (w387038 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, w401135, (w284608 hG).natDegree_map, w476420 hG]
  by_cases hi : i ≤ N
  · rw [w265733 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [w940678]

theorem w533651 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (hi : Irreducible G) :
    Irreducible (w308761 G) := by
  have w935669 : Irreducible (G.map (algebraMap (w387038 K) (FractionRing (w387038 K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((w284608 hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := w476420 hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have w728137 : G.map (algebraMap (w387038 K) (FractionRing (w387038 K))) =
      (f.map w631281).scaleRoots (algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0) ^ a) *
        (g.map w631281).scaleRoots (algebraMap (w387038 K) (FractionRing (w387038 K)) (MvPolynomial.X 0) ^ a) := by
    rw [← w695614 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map w631281).leadingCoeff, (hg.map w631281).leadingCoeff, mul_one]; exact one_ne_zero
  rcases w935669.isUnit_or_isUnit w728137 with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end w439130.D
