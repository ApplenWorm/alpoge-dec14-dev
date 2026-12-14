import P.M76444
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field

noncomputable section

namespace w439130.w893729.v425721

namespace w331849

open Polynomial
open scoped NNReal

variable {K : Type} [Field K]

theorem w744241 (v : Valuation K ℝ≥0) {f : K[X]} (hf : f.Monic) (hc : ∀ i, v (f.coeff i) ≤ 1)
    {x : K} (hx : f.eval x = 0) : v x ≤ 1 := by
  by_contra h
  push Not at h
  set n := f.natDegree with hn
  have hsum : f.eval x = ∑ i ∈ Finset.range n, f.coeff i * x ^ i + x ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul]
  have hxn : x ^ n = -∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hxn
    simp at hxn
  have hle : v (x ^ n) ≤ v x ^ (n - 1) := by
    rw [hxn, Valuation.map_neg]
    refine v.map_sum_le fun i hi => ?_
    rw [v.map_mul, v.map_pow]
    calc v (f.coeff i) * v x ^ i ≤ 1 * v x ^ (n - 1) :=
          mul_le_mul' (hc i) (pow_le_pow_right₀ h.le (by simp at hi; omega))
      _ = v x ^ (n - 1) := one_mul _
  rw [v.map_pow] at hle
  exact absurd hle (not_le.2 (pow_lt_pow_right₀ h (by omega)))

theorem w732626 (v : Valuation K ℝ≥0) {p q : K[X]} (hp : ∀ i, v (p.coeff i) ≤ 1)
    (hq : ∀ i, v (q.coeff i) ≤ 1) (i : ℕ) : v ((p * q).coeff i) ≤ 1 := by
  rw [coeff_mul]
  exact v.map_sum_le fun x _ => by rw [v.map_mul]; exact mul_le_one' (hp _) (hq _)

theorem w839874 (v : Valuation K ℝ≥0) (m : Multiset K) (hm : ∀ r ∈ m, v r ≤ 1) :
    ∀ i, v ((m.map fun a => X - C a).prod.coeff i) ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => intro i; simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine w732626 v (fun j => ?_) (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
    have ha := hm a (Multiset.mem_cons_self a m)
    rw [coeff_sub, coeff_X, coeff_C]
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [ha]

theorem w337000 [CharZero K] (v : Valuation K ℝ≥0) (w573381 : ∀ q : ℚ, v (q : K) ≤ 1) : w072862 v := by
  intro n hn
  have h1 := w573381 n
  have h2 := w573381 (n : ℚ)⁻¹
  have hmul : v (n : K) * v (((n : ℚ)⁻¹ : ℚ) : K) = 1 := by
    rw [← v.map_mul, Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (by exact_mod_cast hn), v.map_one]
  rw [Rat.cast_natCast] at h1
  refine le_antisymm h1 ?_
  calc 1 = v n * v (((n : ℚ)⁻¹ : ℚ) : K) := hmul.symm
    _ ≤ v n * 1 := by gcongr
    _ = v n := mul_one _


theorem finish [CharZero K] (s : Finset K) {d : ℕ}
    (g : MvPolynomial (Fin d) ℚ →ₐ[ℚ] Algebra.adjoin ℚ (s : Set K)) (hg : g.IsIntegral)
    (β : Valuation K ℝ≥0) (hβ : ∀ p, β ((Algebra.adjoin ℚ (s : Set K)).val (g p)) ≤ 1) :
    w072862 β ∧ ∀ a ∈ s, β a ≤ 1 := by
  refine ⟨w337000 β fun q => ?_, fun a ha => ?_⟩
  · have h := hβ (algebraMap ℚ _ q)
    rwa [g.commutes, AlgHom.commutes, eq_ratCast] at h
  · obtain ⟨f, w295639, w000881⟩ := hg ⟨a, Algebra.subset_adjoin ha⟩
    let φ : MvPolynomial (Fin d) ℚ →+* K := (Algebra.adjoin ℚ (s : Set K)).val.toRingHom.comp g.toRingHom
    refine w744241 β (f := f.map φ) (w295639.map φ) (fun i => ?_) ?_
    · rw [coeff_map]
      exact hβ _
    · rw [eval_map]
      have h := congrArg (Algebra.adjoin ℚ (s : Set K)).val.toRingHom w000881
      rw [Polynomial.hom_eval₂, map_zero] at h
      exact h

theorem v798554 (hE : w341328) (hD : w484357) [IsAlgClosed K] {P : Type} [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] (φ : P →+* K) (hφ : Function.Injective φ) (y : K)
    (hy : ¬ ∃ f : P[X], f.Monic ∧ f.eval₂ φ y = 0) :
    ∃ β : Valuation K ℝ≥0, (∀ p, β (φ p) ≤ 1) ∧ 1 < β y := by
  let ι : FractionRing P →+* K := IsFractionRing.lift hφ
  have hι : ∀ p, ι (algebraMap P (FractionRing P) p) = φ p := IsFractionRing.lift_algebraMap hφ
  let _ : Algebra (FractionRing P) K := ι.toAlgebra
  by_cases halg : IsAlgebraic (FractionRing P) y
  · have hint : IsIntegral (FractionRing P) y := halg.isIntegral
    set q := minpoly (FractionRing P) y with hq
    have hqm : q.Monic := minpoly.monic hint
    have w566506 : q.eval₂ ι y = 0 := minpoly.aeval (FractionRing P) y
    obtain ⟨i, hc⟩ : ∃ i, q.coeff i ∉ (algebraMap P (FractionRing P)).range := by
      by_contra w264725
      push Not at w264725
      obtain ⟨f, hf, -, hfm⟩ := lifts_and_degree_eq_and_monic
        ((lifts_iff_coeff_lifts q).2 fun n => RingHom.mem_range.1 (w264725 n)) hqm
      refine hy ⟨f, hfm, ?_⟩
      have hcomp : φ = ι.comp (algebraMap P (FractionRing P)) := RingHom.ext fun p => (hι p).symm
      rw [hcomp, ← eval₂_map, hf, w566506]
    obtain ⟨β, w010988, w971392⟩ := hD P (FractionRing P) (q.coeff i) hc
    obtain ⟨w, hw⟩ := hE (FractionRing P) K β
    have hw' : ∀ a, w (ι a) = β a := hw
    obtain ⟨r, hr, hwr⟩ : ∃ r, q.eval₂ ι r = 0 ∧ 1 < w r := by
      by_contra hno
      push Not at hno
      have hsplit : ((q.map ι).roots.map fun a => X - C a).prod = q.map ι :=
        prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hqm.map ι) IsAlgClosed.card_roots_eq_natDegree
      have h := w839874 w (q.map ι).roots (fun r hr => hno r ?_) i
      · rw [hsplit, coeff_map, hw'] at h
        exact absurd h (not_le.2 w971392)
      · rw [mem_roots (hqm.map ι).ne_zero, IsRoot.def, eval_map] at hr
        exact hr
    have : Fact (Irreducible q) := ⟨minpoly.irreducible hint⟩
    let e1 : AdjoinRoot q →+* K := AdjoinRoot.lift ι y w566506
    let e2 : AdjoinRoot q →+* K := AdjoinRoot.lift ι r hr
    let _ : Algebra (AdjoinRoot q) K := e1.toAlgebra
    obtain ⟨w850106, w466624⟩ := hE (AdjoinRoot q) K (w.comap e2)
    have w237085 : ∀ a, w850106 (e1 a) = w (e2 a) := w466624
    refine ⟨w850106, fun p => ?_, ?_⟩
    · have h1 : φ p = e1 (AdjoinRoot.of q (algebraMap P (FractionRing P) p)) := by
        simp [e1, hι]
      have h2 : e2 (AdjoinRoot.of q (algebraMap P (FractionRing P) p)) = ι (algebraMap P (FractionRing P) p) := by
        simp [e2]
      rw [h1, w237085, h2, hw']
      exact w010988 p
    · have h1 : y = e1 (AdjoinRoot.root q) := (AdjoinRoot.lift_root (h := w566506)).symm
      have h2 : e2 (AdjoinRoot.root q) = r := AdjoinRoot.lift_root (h := hr)
      rw [h1, w237085, h2]
      exact hwr
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact halg isAlgebraic_zero
    have w592256 : Transcendental (FractionRing P) y⁻¹ := fun h => halg (by simpa using h.inv)
    let j : (FractionRing P)[X] →+* K := (aeval y⁻¹ : (FractionRing P)[X] →ₐ[FractionRing P] K).toRingHom
    have hj : Function.Injective j := transcendental_iff_injective.1 w592256
    let ι2 : FractionRing (FractionRing P)[X] →+* K := IsFractionRing.lift hj
    have w180760 : ∀ p, ι2 (algebraMap _ (FractionRing (FractionRing P)[X]) p) = j p :=
      IsFractionRing.lift_algebraMap hj
    let _ : Algebra (FractionRing (FractionRing P)[X]) K := ι2.toAlgebra
    have hX : algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 X_ne_zero
    have hc : (algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) X)⁻¹ ∉
        (algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X])).range := by
      rintro ⟨p, hp⟩
      have h1 : algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) (X * p) =
          algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) 1 := by
        rw [map_mul, hp, mul_inv_cancel₀ hX, map_one]
      exact not_isUnit_X (IsUnit.of_mul_eq_one _ (IsFractionRing.injective _ _ h1))
    obtain ⟨β, w010988, w971392⟩ := hD (FractionRing P)[X] (FractionRing (FractionRing P)[X]) _ hc
    obtain ⟨w, hw⟩ := hE (FractionRing (FractionRing P)[X]) K β
    have hw' : ∀ a, w (ι2 a) = β a := hw
    refine ⟨w, fun p => ?_, ?_⟩
    · have h : φ p = ι2 (algebraMap _ _ (C (algebraMap P (FractionRing P) p))) := by
        rw [w180760]
        simp only [j, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact (hι p).symm
      rw [h, hw']
      exact w010988 _
    · have h : y = ι2 (algebraMap (FractionRing P)[X] (FractionRing (FractionRing P)[X]) X)⁻¹ := by
        rw [map_inv₀, w180760]
        simp [j]
      rw [h, hw']
      exact w971392

theorem w735181 (hE : w341328) (hD : w484357) [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K)
    (hy : ¬ IsIntegral (Algebra.adjoin ℚ (s : Set K)) y) :
    ∃ β : Valuation K ℝ≥0, w072862 β ∧ (∀ a ∈ s, β a ≤ 1) ∧ 1 < β y := by
  have : Algebra.FiniteType ℚ (Algebra.adjoin ℚ (s : Set K)) :=
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ (Algebra.adjoin ℚ (s : Set K))
  let φ : MvPolynomial (Fin d) ℚ →+* K := (Algebra.adjoin ℚ (s : Set K)).val.toRingHom.comp g.toRingHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp hinj
  obtain ⟨β, hβ, w185832⟩ := v798554 hE hD φ hφ y (by
    rintro ⟨f, hfm, hf⟩
    refine hy ⟨f.map g.toRingHom, hfm.map _, ?_⟩
    rw [eval₂_map]
    exact hf)
  obtain ⟨h1, h2⟩ := finish s g hint β hβ
  exact ⟨β, h1, h2, w185832⟩

end w331849

open w331849 in
theorem w172511 : w985652 := fun hE hD K _ _ _ s y h => by
  by_contra hy
  obtain ⟨β, hβ, hs, hy'⟩ := w735181 hE hD s y hy
  exact absurd (h β hβ hs) (not_le.2 hy')

end w439130.w893729.v425721
