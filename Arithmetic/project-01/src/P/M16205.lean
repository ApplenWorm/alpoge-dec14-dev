module
public import P.M53833
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section
namespace w439130.w611278.w561494
open Polynomial
open scoped NNReal

namespace w156989

variable {F : Type} [Field F]

theorem w794822 {R : Type} [CommRing R] [Algebra R F] (v : Valuation F ℝ≥0)
    (hR : ∀ r, v (algebraMap R F r) ≤ 1) {z : F} (hz : IsIntegral R z) : v z ≤ 1 := by
  obtain ⟨p, hp, hz⟩ := hz
  by_contra! h
  rw [hp.as_sum, eval₂_add, eval₂_X_pow, eval₂_finset_sum, add_eq_zero_iff_eq_neg] at hz
  have key : v (∑ i ∈ Finset.range p.natDegree, eval₂ (algebraMap R F) z (C (p.coeff i) * X ^ i)) <
      v z ^ p.natDegree :=
    v.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans h).ne') fun i hi => by
      rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (hR _)).trans_lt (pow_lt_pow_right₀ h (Finset.mem_range.1 hi))
  have e : v z ^ p.natDegree = v (∑ i ∈ Finset.range p.natDegree, eval₂ (algebraMap R F) z (C (p.coeff i) * X ^ i)) := by
    rw [← map_pow, hz, Valuation.map_neg]
  rw [← e] at key
  exact lt_irrefl _ key

theorem w188078 {R : Type} [CommRing R] [Algebra R F] (x : F) :
    ∀ (n : ℕ) (g : (integralClosure R F)[X]), g.natDegree ≤ n → aeval x g = 0 →
      ∃ q : (integralClosure R F)[X], g.map (algebraMap _ F) = (X - C x) * q.map (algebraMap _ F) := by
  intro n
  induction n with
  | zero =>
    intro g hg h
    refine ⟨0, ?_⟩
    have hc : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hg)
    rw [hc, aeval_C] at h
    have h0 : g.coeff 0 = 0 := by simpa using h
    rw [hc, h0]; simp
  | succ n ih =>
    intro g hg h
    by_cases hd : g.natDegree ≤ n
    · exact ih g hd h
    have hn : g.natDegree = n + 1 := by omega
    obtain ⟨t, ht⟩ : ∃ t : integralClosure R F, algebraMap _ F t = algebraMap _ F g.leadingCoeff * x :=
      ⟨⟨_, isIntegral_trans _ (isIntegral_leadingCoeff_smul g x h)⟩, by
        show g.leadingCoeff • x = _; rw [Algebra.smul_def]⟩
    have e₁ : aeval x g.eraseLead + algebraMap _ F g.leadingCoeff * x ^ (n + 1) = 0 := by
      have := congrArg (aeval x) (eraseLead_add_C_mul_X_pow g)
      rw [h, hn] at this
      simpa only [map_add, map_mul, aeval_C, aeval_X_pow] using this
    obtain ⟨q, hq⟩ := ih (g.eraseLead + C t * X ^ n)
      (natDegree_add_le_of_degree_le ((eraseLead_natDegree_le g).trans (by omega)) (natDegree_C_mul_X_pow_le _ _))
      (by simp only [map_add, map_mul, aeval_C, aeval_X_pow, ht]; linear_combination e₁)
    refine ⟨q + C g.leadingCoeff * X ^ n, ?_⟩
    have e₂ : g = g.eraseLead + C t * X ^ n - C t * X ^ n + C g.leadingCoeff * X ^ (n + 1) := by
      rw [add_sub_cancel_right, ← hn]; exact (eraseLead_add_C_mul_X_pow g).symm
    conv_lhs => rw [e₂]
    rw [Polynomial.map_add, Polynomial.map_sub, hq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ht,
      C_mul]
    ring

theorem w889624 {E : Type} [Field E] [Algebra E F] (A : ValuationSubring E) [Algebra A F]
    [IsScalarTower A E F] [FiniteDimensional E F] [Algebra.IsSeparable E F] {y : F} (hy : Algebra.adjoin E {y} = ⊤)
    (w771466 : IsIntegral A y) (h₀ : aeval y (derivative (minpoly E y)) ≠ 0) {z : F} (hz : IsIntegral A z) :
    aeval y (derivative (minpoly E y)) * z ∈ Algebra.adjoin A {y} := by
  have hmem : z ∈ (Algebra.traceForm E F).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Submodule.mem_one, Algebra.traceForm_apply]
    have hw' : IsIntegral A w := Algebra.adjoin_le (S := integralClosure A F) (Set.singleton_subset_iff.2 w771466) hw
    exact IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (hz.mul hw'))
  rw [traceForm_dualSubmodule_adjoin A E hy w771466, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, rfl⟩ := hmem
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h₀, one_mul]
  exact hb

theorem w810105 {E R : Type} [Field E] [Algebra E F] [Algebra.IsAlgebraic E F] [CommRing R] [Algebra R F]
    (v : Valuation F ℝ≥0) (hR : ∀ r, v (algebraMap R F r) ≤ 1)
    (hE : ∀ e : E, v (algebraMap E F e) ≤ 1 → IsIntegral R (algebraMap E F e)) {x : F} (hx : v x ≤ 1) :
    ∃ s : F, IsIntegral R s ∧ IsIntegral R (x * s) ∧ v s = 1 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly E x := ⟨_, rfl⟩
  have w295639 : m.Monic := hm ▸ minpoly.monic (Algebra.IsIntegral.isIntegral x)
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (m.natDegree + 1))
    (fun j => v (algebraMap E F (m.coeff j))) ⟨0, by simp⟩
  have hc : 1 ≤ v (algebraMap E F (m.coeff k₀)) := by
    have := hmax m.natDegree (by simp)
    rwa [w295639.coeff_natDegree, map_one, map_one] at this
  have hc₀ : m.coeff k₀ ≠ 0 := fun h => by simp [h] at hc
  have hle : ∀ j, v (algebraMap E F (m.coeff j)) ≤ v (algebraMap E F (m.coeff k₀)) := fun j => by
    by_cases hj : j ≤ m.natDegree
    · exact hmax j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj)]; simp
  have w639332 : ∀ j, v (algebraMap E F ((m.coeff k₀)⁻¹ * m.coeff j)) ≤ 1 := fun j => by
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    exact (inv_mul_le_one₀ (zero_lt_one.trans_le hc)).2 (hle j)
  obtain ⟨g, hg⟩ : ∃ g : (integralClosure R F)[X], g.map (algebraMap _ F) =
      (C (m.coeff k₀)⁻¹ * m).map (algebraMap E F) :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap (integralClosure R F) F) _).2 fun n =>
      ⟨⟨_, hE _ (w639332 n)⟩, by rw [coeff_map, coeff_C_mul]; rfl⟩)
  have w432456 : aeval x g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hg, eval_map, ← aeval_def, map_mul, aeval_C, hm, minpoly.aeval, mul_zero]
  obtain ⟨q, hq⟩ := w188078 x _ g le_rfl w432456
  rw [mul_comm] at hq
  obtain ⟨G, hG⟩ : ∃ G : ℕ → F, ∀ j, G j = algebraMap (integralClosure R F) F (g.coeff j) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → F, ∀ j, Q j = algebraMap (integralClosure R F) F (q.coeff j) := ⟨_, fun _ => rfl⟩
  have w990063 : ∀ j, IsIntegral R (G j) := fun j => by rw [hG]; exact (g.coeff j).2
  have w442647 : ∀ j, IsIntegral R (Q j) := fun j => by rw [hQ]; exact (q.coeff j).2
  have w417284 : ∀ j, v (G j) ≤ 1 := fun j => w794822 v hR (w990063 j)
  have rel : ∀ j, G (j + 1) = Q j - Q (j + 1) * x := fun j => by
    have := congrArg (coeff · (j + 1)) hq
    simp only [coeff_map, coeff_mul_X_sub_C] at this
    rw [hG, hQ, hQ]; exact this
  have w595347 : G 0 = -(Q 0 * x) := by
    have := congrArg (coeff · 0) hq
    simp only [coeff_map, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero] at this
    rw [hG, hQ]; linear_combination this
  have w723505 : ∀ j, G j = algebraMap E F ((m.coeff k₀)⁻¹ * m.coeff j) := fun j => by
    rw [hG, ← coeff_map, hg, coeff_map, coeff_C_mul]
  have w673215 : v (G k₀) = 1 := by rw [w723505, inv_mul_cancel₀ hc₀, map_one, map_one]
  have w120599 : k₀ ≤ m.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₀)
  have w654377 : v (G (Nat.findGreatest (fun j => v (G j) = 1) m.natDegree)) = 1 := Nat.findGreatest_spec (P := fun j => v (G j) = 1) w120599 w673215
  have w713233 : ∀ j, Nat.findGreatest (fun j => v (G j) = 1) m.natDegree < j → v (G j) < 1 := fun j hj => by
    refine lt_of_le_of_ne (w417284 j) fun h => ?_
    by_cases w525050 : j ≤ m.natDegree
    · exact Nat.findGreatest_is_greatest hj w525050 h
    · rw [w723505, coeff_eq_zero_of_natDegree_lt (not_le.1 w525050), mul_zero, map_zero, map_zero] at h
      exact zero_ne_one h
  generalize Nat.findGreatest (fun j => v (G j) = 1) m.natDegree = k at w654377 w713233
  have down : ∀ d j, (q.map (algebraMap _ F)).natDegree < j + d → k ≤ j → v (Q j) < 1 := by
    intro d
    induction d with
    | zero =>
      intro j hj _
      rw [hQ, ← coeff_map, coeff_eq_zero_of_natDegree_lt (by simpa using hj), map_zero]
      exact zero_lt_one
    | succ d ih =>
      intro j hj hkj
      have h₁ := ih (j + 1) (by omega) (by omega)
      have e : Q j = G (j + 1) + Q (j + 1) * x := by rw [rel]; ring
      rw [e]
      refine v.map_add_lt (w713233 _ (by omega)) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hx).trans_lt h₁
  have w341817 : ∀ j, k ≤ j → v (Q j) < 1 := fun j => down ((q.map (algebraMap _ F)).natDegree + 1) j (by omega)
  cases k with
  | zero =>
    exfalso
    have h₀ : v (G 0) ≤ v (Q 0) := by
      rw [w595347, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_right zero_le hx
    exact (ne_of_lt (h₀.trans_lt (w341817 0 le_rfl))) w654377
  | succ k =>
    refine ⟨Q k, w442647 k, ?_, ?_⟩
    · cases k with
      | zero => rw [show x * Q 0 = -G 0 by rw [w595347]; ring]; exact (w990063 0).neg
      | succ j => rw [show x * Q (j + 1) = Q j - G (j + 1) by rw [rel]; ring]; exact (w442647 j).sub (w990063 _)
    · have e : Q k = G (k + 1) + Q (k + 1) * x := by rw [rel]; ring
      have hlt : v (Q (k + 1) * x) < v (G (k + 1)) := by
        rw [w654377, map_mul]; exact (mul_le_of_le_one_right zero_le hx).trans_lt (w341817 _ le_rfl)
      rw [e, Valuation.map_add_eq_of_lt_left v hlt, w654377]

end w156989

public theorem w442667 : w652228 := by
  intro _ E F _ _ _ v y ⟨hint, hgen, hcoeff, hderiv⟩ x hx
  classical
  let A := (v.comap (algebraMap E F)).valuationSubring
  letI : Algebra A F := ((algebraMap E F).comp (algebraMap A E)).toAlgebra
  haveI : IsScalarTower A E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w817848 : ∀ e : E, e ∈ A ↔ v (algebraMap E F e) ≤ 1 := fun e => Valuation.mem_valuationSubring_iff _ _
  have hA : ∀ r : A, v (algebraMap A F r) ≤ 1 := fun r => (w817848 r).1 r.2
  have hadj : Algebra.adjoin E {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional E F := ⟨by simpa [hadj] using hint.fg_adjoin_singleton⟩
  have hd₀ : aeval y (derivative (minpoly E y)) ≠ 0 := fun h => by
    rw [h, map_zero] at hderiv; exact zero_ne_one hderiv
  haveI : Algebra.IsSeparable E F := by
    have hsep : IsSeparable E y := (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h => by
      rw [h, map_zero] at hd₀; exact hd₀ rfl
    have : Algebra.IsSeparable E (IntermediateField.adjoin E {y}) := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E F).2 hsep
    exact AlgEquiv.Algebra.isSeparable ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have w771466 : IsIntegral A y := by
    obtain ⟨p, hp, -, w295639⟩ := lifts_and_degree_eq_and_monic
      ((lifts_iff_coeff_lifts (f := algebraMap A E) _).2 fun n => ⟨⟨_, (w817848 _).2 (hcoeff n)⟩, rfl⟩)
      (minpoly.monic hint)
    refine ⟨p, w295639, ?_⟩
    rw [IsScalarTower.algebraMap_eq A E F, ← eval₂_map, hp]
    exact minpoly.aeval E y
  obtain ⟨s, hs, hxs, w573381⟩ := w156989.w810105 (E := E) v hA
    (fun e he => isIntegral_algebraMap (R := A) (A := F) (x := (⟨e, (w817848 e).2 he⟩ : A))) hx
  have sub : ∀ z ∈ Algebra.adjoin A {y},
      z ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z h => rw [Set.mem_singleton_iff.1 h]; exact Subring.subset_closure (Set.mem_insert _ _)
    | algebraMap r => exact Subring.subset_closure (Set.mem_insert_of_mem _ ⟨⟨r, rfl⟩, hA r⟩)
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  refine ⟨_, sub _ (w156989.w889624 A hadj w771466 hd₀ hxs), _, sub _ (w156989.w889624 A hadj w771466 hd₀ hs),
    ?_, by ring⟩
  rw [map_mul, hderiv, w573381, one_mul]

end w439130.w611278.w561494
