import Mathlib
import P.M44476
import P.M22680
import P.M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.S.w504245

open Polynomial

noncomputable def w184345 {A : Type} [CommRing A] (D : A → A) (p : A[X]) : A[X] :=
  p.sum fun n a => C (D a) * X ^ n

theorem w870064 {A : Type} [CommRing A] (D : A → A) (hD : D 0 = 0) (p : A[X]) (m : ℕ) :
    (w184345 D p).coeff m = D (p.coeff m) := by
  classical
  simp only [w184345, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Polynomial.mem_support_iff, not_not] at h
    rw [h, hD]

theorem w309563 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) (D : A → A)
    (w855606 : ∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) (p : A[X]) (z : B) :
    D' (aeval z p) = aeval z (w184345 D p) + aeval z (derivative p) * D' z := by
  have h1 : aeval z p = ∑ n ∈ p.support, algebraMap A B (p.coeff n) * z ^ n := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have h2 : aeval z (w184345 D p) = ∑ n ∈ p.support, algebraMap A B (D (p.coeff n)) * z ^ n := by
    simp only [w184345, Polynomial.sum_def, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  have h3 : aeval z (derivative p) =
      ∑ n ∈ p.support, algebraMap A B (p.coeff n) * (n : B) * z ^ (n - 1) := by
    rw [derivative_apply, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_natCast]
  rw [h1, h2, h3, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, w855606]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

def w205974 {K F : Type} [Field K] [Field F] [Algebra K F] (δ : Derivation K F F) :
    IntermediateField K F where
  carrier := {f | δ f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def w469473 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) : IntermediateField C F where
  carrier := {f | f ∈ E ∧ δ f ∈ E}
  mul_mem' {a b} ha hb := by
    obtain ⟨w350689, w158765⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨mul_mem w350689 hb1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem w350689 hb2) (mul_mem hb1 w158765)
  one_mem' := ⟨one_mem E, by rw [Derivation.map_one_eq_zero]; exact zero_mem E⟩
  add_mem' {a b} ha hb := by
    obtain ⟨w350689, w158765⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨add_mem w350689 hb1, by rw [map_add]; exact add_mem w158765 hb2⟩
  zero_mem' := ⟨zero_mem E, by rw [map_zero]; exact zero_mem E⟩
  algebraMap_mem' c := ⟨E.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem E⟩
  inv_mem' a ha := by
    obtain ⟨w350689, w158765⟩ := ha
    refine ⟨inv_mem w350689, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem w350689) 2)) w158765

def v625225 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) (hE : ∀ f ∈ E, δ f ∈ E) : Derivation C E E where
  toFun f := ⟨δ f, hE f f.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

def w593922 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

theorem v407508 {K F : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (E : IntermediateField K F) (δ : Derivation K F F) (hE : ∀ e ∈ E, δ e = 0) (a : F)
    (ha : IsAlgebraic E a) : δ a = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hint : IsIntegral E a := ha.isIntegral
  have hsep : (minpoly E a).Separable := (minpoly.irreducible hint).separable
  have h := w309563 δ (fun _ : E => (0 : E)) (fun e => by rw [map_zero]; exact hE e e.2)
    (minpoly E a) a
  have h0 : w184345 (fun _ : E => (0 : E)) (minpoly E a) = 0 := by
    simp [w184345, Polynomial.sum_def]
  simp only [h0, minpoly.aeval, map_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem w509251 {K F : Type} [Field K] [Field F] [Algebra K F] (B : Set F) (a : F)
    (h : IsAlgebraic (Algebra.adjoin K B) a) : IsAlgebraic (IntermediateField.adjoin K B) a :=
  h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin K B)

end w211692.S.w504245

namespace w211692.S

open Polynomial w211692.S.w504245

theorem w213344 : w211692.S.w906197 := by
  intro K F _ _ _ _ δ y hy
  have hint : IsIntegral K y := hy.isIntegral
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have h := δ.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K y))

theorem w353463 : w211692.S.w356632 := by
  intro C F _ _ _ δ S hS
  have hle : IntermediateField.adjoin C S ≤ w469473 δ (IntermediateField.adjoin C S) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨IntermediateField.subset_adjoin C S hy, hS y hy⟩
  have hE : ∀ f ∈ IntermediateField.adjoin C S, δ f ∈ IntermediateField.adjoin C S :=
    fun f hf => (hle hf).2
  exact ⟨v625225 δ _ hE, fun f => rfl⟩

theorem w106275 : w211692.S.w106478 := by
  intro C F _ _ _ _ δ L hL y hy
  have : CharZero L := ⟨fun m n h => by simpa using congrArg (algebraMap L F) h⟩
  have hint : IsIntegral L y := hy.isIntegral
  have hsep : (minpoly L y).Separable := (minpoly.irreducible hint).separable
  have h := w309563 δ (v625225 δ L hL) (fun a => rfl) (minpoly L y) y
  rw [minpoly.aeval, map_zero] at h
  have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval L y)
  have hmem : ∀ q : L[X], aeval y q ∈ IntermediateField.adjoin L {y} := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin L {y} (Polynomial.aeval_mem_adjoin_singleton L y)
  have key : δ y = -(aeval y (w184345 (v625225 δ L hL) (minpoly L y))) /
      aeval y (derivative (minpoly L y)) := by
    rw [eq_div_iff w713276]
    linear_combination (-1 : F) * h
  rw [key]
  exact div_mem (neg_mem (hmem _)) (hmem _)

theorem w099536 (hG : w733392.G.w506618) : w211692.S.w537287 := by
  intro C F F' _ _ _ _ _ _ _ _ _ _ D hD
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨D', hD', -⟩ := hG C F F' D
  refine ⟨D', hD', fun f' hf' => ?_⟩
  have hint : IsIntegral F f' := Algebra.IsIntegral.isIntegral f'
  have h := w309563 D' D hD' (minpoly F f') f'
  rw [hf', mul_zero, add_zero, minpoly.aeval, map_zero] at h
  have w105227 : w184345 D (minpoly F f') = 0 := by
    by_contra w713276
    have h1 := minpoly.degree_le_of_ne_zero F f' w713276 h.symm
    have h2 : (w184345 D (minpoly F f')).degree < (minpoly F f').degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint),
        Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [w870064 D (map_zero D)]
      rcases hm.lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      · rw [← heq, (minpoly.monic hint).coeff_natDegree, Derivation.map_one_eq_zero]
    exact absurd h1 (not_le.mpr h2)
  have hc : ∀ n, (minpoly F f').coeff n ∈ Set.range (algebraMap C F) := fun n => by
    have := congrArg (fun q => q.coeff n) w105227
    simp only [w870064 D (map_zero D), Polynomial.coeff_zero] at this
    obtain ⟨c, hc⟩ := hD _ this
    exact ⟨c, hc⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap C F) (minpoly F f')).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap C F) (minpoly F f')).mpr hc)
  have w190203 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hint hq.symm
  have hqa : aeval f' q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]
  have w228820 : IsIntegral C f' := IsAlgebraic.isIntegral (show IsAlgebraic C f' from ⟨q, w190203, hqa⟩)
  have w795580 := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible w228820)
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp ((minpoly.degree_eq_one_iff).mp w795580)
  exact ⟨c, hc⟩

theorem w531727 : w211692.S.w537287 := w099536 w733392.G.w774793

theorem w157187 : w211692.S.w077745 := by
  classical
  intro K F _ _ _ _ hfg
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid K F).exists_isBasis (↑S : Set F) (by simp)
  obtain ⟨w222065, hBS, w527172⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have w351976 : B.Finite := S.finite_toSet.subset hBS
  have : Fintype B := w351976.fintype
  let φ : Derivation K F F →ₗ[F] (B → F) :=
    { toFun := fun δ b => δ b
      map_add' := fun δ₁ δ₂ => by ext b; simp
      map_smul' := fun c δ => by ext b; simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ
    have hB0 : ∀ b ∈ B, δ b = 0 := fun b hb => by
      simpa [φ] using congrFun hδ ⟨b, hb⟩
    have hle : IntermediateField.adjoin K B ≤ w205974 δ := IntermediateField.adjoin_le_iff.mpr hB0
    have hS0 : ∀ a ∈ (↑S : Set F), δ a = 0 := fun a ha =>
      v407508 (IntermediateField.adjoin K B) δ (fun e he => hle he) a (w509251 B a (w527172 a ha))
    have htop : (⊤ : IntermediateField K F) ≤ w205974 δ := by
      rw [← hS]
      exact IntermediateField.adjoin_le_iff.mpr hS0
    ext f
    rw [Derivation.zero_apply]
    exact htop IntermediateField.mem_top
  have : Module.Finite F (Derivation K F F) := Module.Finite.of_injective φ hinj
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank F (Derivation K F F) ≤ Fintype.card B := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h2 : (Fintype.card B : ℕ∞) = v857391 K B := by
    unfold w211692.v857391
    rw [(AlgebraicIndependent.matroid_indep_iff.mpr w222065).eRk_eq_encard,
      Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h3 : v857391 K B ≤ v857391 K (Set.univ : Set F) :=
    (AlgebraicIndependent.matroid K F).eRk_mono (Set.subset_univ B)
  calc (Module.finrank F (Derivation K F F) : ℕ∞) ≤ Fintype.card B := by exact_mod_cast h1
    _ = v857391 K B := h2
    _ ≤ v857391 K (Set.univ : Set F) := h3

theorem w633953 (w417284 : w733392.G.w519773) (w688451 : w733392.G.w506618) : w211692.S.w175782 := by
  classical
  intro K F _ _ _ _ hfg y hy
  obtain ⟨S, hS⟩ := hfg
  have w380773 : (AlgebraicIndependent.matroid K F).Indep {y} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (⟨y, Set.mem_singleton y⟩ : ({y} : Set F))).mpr hy
  obtain ⟨B, hB, w310462⟩ := w380773.subset_isBasis_of_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert y (↑S : Set F))) (by simp)
  obtain ⟨w222065, hBX, w527172⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have w687631 : y ∈ B := w310462 (Set.mem_singleton y)
  let x : B → F := fun b => (b : F)
  have hx : AlgebraicIndependent K x := w222065
  have hrange : Set.range x = B := Subtype.range_coe
  have w329618 : ∀ a ∈ insert y (↑S : Set F), IsAlgebraic (Algebra.adjoin K (Set.range x)) a := by
    rw [hrange]; exact w527172
  let E := IntermediateField.adjoin K (Set.range x)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have w155722 : ∀ a ∈ insert y (↑S : Set F), IsIntegral E a := fun a ha =>
    (w509251 (Set.range x) a (w329618 a ha)).isIntegral
  have w695223 : IntermediateField.adjoin E (↑S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K (↑S : Set F) := by
      rw [hS]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin K (↑S : Set F) ≤
        (IntermediateField.adjoin E (↑S : Set F)).restrictScalars K :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E _ hs
    exact hle hz
  have : FiniteDimensional E (IntermediateField.adjoin E (↑S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a ha => w155722 a (Set.mem_insert_of_mem y ha)
  have : FiniteDimensional E F :=
    ((IntermediateField.equivOfEq w695223).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  let e := hx.aevalEquivField
  let w109557 : Derivation K (MvPolynomial B K) (MvPolynomial B K) := MvPolynomial.pderiv ⟨y, w687631⟩
  obtain ⟨D1, hD1, -⟩ := w417284 K (MvPolynomial B K) (FractionRing (MvPolynomial B K))
    (nonZeroDivisors _) w109557
  obtain ⟨w033410, w453659, -⟩ := w688451 K E F (w593922 e D1)
  refine ⟨w033410, ?_⟩
  have w716559 : y ∈ E := IntermediateField.subset_adjoin K (Set.range x) (⟨⟨y, w687631⟩, rfl⟩ : y ∈ Set.range x)
  have he : e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
      (MvPolynomial.X ⟨y, w687631⟩)) = (⟨y, w716559⟩ : E) := by
    apply Subtype.ext
    rw [hx.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hsymm : e.symm (⟨y, w716559⟩ : E) =
      algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
        (MvPolynomial.X ⟨y, w687631⟩) :=
    e.symm_apply_eq.mpr he.symm
  have w107972 : w593922 e D1 (⟨y, w716559⟩ : E) = 1 := by
    show e (D1 (e.symm (⟨y, w716559⟩ : E))) = 1
    rw [hsymm, hD1]
    simp [w109557]
  have h1 : w033410 y = w033410 (algebraMap E F (⟨y, w716559⟩ : E)) := rfl
  rw [h1, w453659, w107972, map_one]

theorem w142889 : w211692.S.w175782 := w633953 w733392.G.w850572 w733392.G.w774793

end w211692.S
