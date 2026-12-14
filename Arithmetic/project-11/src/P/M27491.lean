import P.M39600

noncomputable section
namespace w403962.w897473
open Polynomial

variable {K : Type} [Field K]

def w570433 (d : ℕ) (c : K[X]) : w439130.D.w387038 K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem w702048 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem w629575 {F : w439130.D.w387038 K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← w702048]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem w401983 (m : Fin 2 →₀ ℕ) (c : K) :
    w206176 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [w206176, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem w027942 (F : w439130.D.w387038 K) :
    w206176 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [w206176, map_sum]
  exact Finset.sum_congr rfl fun m _ => w401983 m _

private theorem w052350 (F F' : w439130.D.w387038 K) :
    w206176 (F * F') = w206176 F * w206176 F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem w237173 (d : ℕ) (c : K[X]) : (w570433 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (w702048 _).trans (by simp at hj ⊢; omega)

theorem w394322 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    w206176 (w570433 d c) = c := by
  rw [w570433, w206176, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (w401983 _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem w648388 {F : w439130.D.w387038 K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (w206176 F).natDegree ≤ d := by
  rw [w027942]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := w629575 hF hm
  omega

private theorem w045993 {F : w439130.D.w387038 K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (w206176 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [w027942, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := w629575 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem w248833 {F : w439130.D.w387038 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (w254759 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (w206176 F).natDegree = d :=
  (w648388 hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [w045993 hF]))

private def w688538 : FractionRing (w439130.D.w387038 K) :=
  algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K)) (MvPolynomial.X 0)

private def w675239 : K[X] →+* FractionRing (w439130.D.w387038 K) :=
  eval₂RingHom ((algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K))).comp MvPolynomial.C)
    (algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K)) (MvPolynomial.X 1) / w688538)

private theorem w265733 {F : w439130.D.w387038 K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K)) F =
      w688538 ^ d * w675239 (w206176 F) := by
  have hx : (w688538 : FractionRing (w439130.D.w387038 K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [w027942, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← w629575 hF hm, pow_add]
  simp only [w675239, w688538, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem w251805 {F F' : w439130.D.w387038 K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : w206176 F = w206176 F') : F = F' :=
  IsFractionRing.injective (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K)) (by
    rw [w265733 hF, w265733 hF', h])

theorem w380312 {D : w439130.D.w387038 K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ w206176 D) :
    w570433 h.natDegree h ∣ D := by
  by_cases h0 : w206176 D = 0
  · rw [w251805 hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, w206176, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have w532320 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have w767044 : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have w795580 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul w767044 w532320, ← hk]; exact w648388 hD
  refine ⟨w570433 (δ - h.natDegree) k, w251805 hD ?_ ?_⟩
  · have := (w237173 h.natDegree h).mul
      (w237173 (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [w052350, w394322 le_rfl,
      w394322 (by omega), hk]

theorem w410689 {h : K[X]} (h0 : h ≠ 0) :
    (w570433 h.natDegree h).totalDegree = h.natDegree :=
  (w237173 _ _).totalDegree fun e => h0 (by
    rw [← w394322 (c := h) le_rfl, e, w206176, map_zero])

theorem w344811 (G : (w439130.D.w387038 K)[X]) (i : ℕ) :
    (w295700 G).coeff i = w206176 (G.coeff i) := by
  simp [w295700, w206176]

theorem w085834 {a N : ℕ} {G : (w439130.D.w387038 K)[X]} (hG : w439130.D.w042895 a N G) :
    (w295700 G).Monic :=
  hG.monic.map _

theorem w974083 {a N : ℕ} {G : (w439130.D.w387038 K)[X]} (hG : w439130.D.w042895 a N G) :
    (w295700 G).natDegree = N := by
  rw [w295700, hG.monic.natDegree_map, hG.deg]

private theorem w772574 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) :
    ((w295700 G).map w675239).scaleRoots (w688538 ^ a) =
      G.map (algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, w344811,
    (w085834 hG).natDegree_map, w974083 hG]
  by_cases hi : i ≤ N
  · rw [w265733 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [w206176]

theorem w537833 {a N : ℕ} {G : (w439130.D.w387038 K)[X]} (hG : w439130.D.w042895 a N G)
    (hi : Irreducible G) :
    Irreducible (w295700 G) := by
  have w935669 : Irreducible (G.map (algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (w085834 hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← w974083 hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have w728137 : G.map (algebraMap (w439130.D.w387038 K) (FractionRing (w439130.D.w387038 K))) =
      (f.map w675239).scaleRoots (w688538 ^ a) *
        (g.map w675239).scaleRoots (w688538 ^ a) := by
    rw [← w772574 hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (w935669.isUnit_or_isUnit w728137).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map w675239, ← natDegree_scaleRoots _ (w688538 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map w675239, ← natDegree_scaleRoots _ (w688538 ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end w403962.w897473
