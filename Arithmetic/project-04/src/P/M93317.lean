import Mathlib
import P.M24674
import P.M72770
import P.M81890

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E

namespace w852330

open MvPolynomial w733392.G

section w533961

variable {w871030 : Type} [Field w871030] [CharZero w871030]

theorem w845102 (z : ℕ) (η : Fin 10 → w871030) : CharZero (w943568 z η) := inferInstance

noncomputable def w221072 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) :
    Fin 10 → Polynomial (w943568 z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem w210769 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (i : Fin 10) :
    (w221072 z η w i).natDegree ≤ 1 := by
  unfold w221072
  split_ifs <;> simp

theorem w624457 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ w515026 z) :
    Polynomial.aeval (η w) (aeval (w221072 z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (w221072 z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [w515026] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold w221072
    by_cases w116273 : i = w
    · subst w116273; simp
    · rw [if_neg w116273, dif_pos (by
        have : i.val ≠ w.val := fun h => w116273 (Fin.ext h)
        omega)]
      simp

theorem w382541 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (w221072 z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (w943568 z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (w943568 z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (w210769 z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem w847821 (z : ℕ) (η : Fin 10 → w871030)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ w515026 z) (w055743 : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [w515026, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact w055743 (by rw [h2, map_zero])

theorem w413278 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (w943568 z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have w102701 : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [w102701] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem w971161 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (w943568 z η) {η w}).restrictScalars ℚ = w215002 z η := by
  unfold w943568
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold w215002
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, w009923]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem w843001 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (w943568 z η) {η w}) w871030 =
      Module.finrank (w215002 z η) w871030 := by
  rw [← w971161 z η w hw]
  rfl

end w533961

end w852330


open MvPolynomial w733392.G w852330 in
theorem w312656 (h5 : w008758) : w873100 := by
  classical
  intro F _ _ w871030 _ _ z δ γ β ξ m η v hz hδ hγ hβ w631905 hgen w672845 w867565 w961853
  obtain ⟨b, ⟨w674330, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ w631905 (by simp) w672845
    (le_trans w688363.w127187 (Nat.one_le_two_pow)) w867565
  have hex : ∃ n, ∃ h : n < w957363 δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨w674330, w674330.2, hi1⟩
  obtain ⟨w077182, w464650⟩ := Nat.find_spec hex
  have w800715 : ∀ n (h : n < w957363 δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < w957363 δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → w871030 := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos w077182]
    exact w464650
  · intro i
    by_cases h : i.val + Nat.find hex < w957363 δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (w957363 δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ w534134 z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have w130709 : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < w957363 δ + 1 by omega), w800715 n (by omega) hn', map_zero,
          zero_mul]
    have w539582 : ∑ n ∈ Finset.range (Nat.find hex),
        c (w957363 δ + 1 + n) * x ^ (w957363 δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (w957363 δ + 1 + n < w957363 δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (w957363 δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (w957363 δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (w957363 δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (w957363 δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - w130709 + hS + w539582
    have w694113 : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (w957363 δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have w033666 := (mul_eq_zero.mp w694113).resolve_left (pow_ne_zero _ w961853)
    rw [← w033666, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial w733392.G w852330 in
theorem w596301 (h5 : w873100) : w383368 := by
  classical
  intro F _ _ w871030 _ _ z δ γ ξ m η v w hw hδ hγ w631905 hgen w672845 w961853 nu π w710571
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, w055743, hb, hsum⟩ := h5 F w871030 z δ γ (w061632 v + 1) ξ m η v hz hδ hγ (by omega) w631905 hgen
    w672845 (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) w961853
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (w943568 z η) := w845102 z η
  have w592256 := w413278 z η w hw hgen.2.1
  have hfr := w843001 z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (w943568 z η) {η w}) w871030 := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (w221072 z η w) (b i)) = aeval η (b i) :=
    fun i => w624457 z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (w957363 δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (w873623 w710571 _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have w713276 : aeval η (b 0) ≠ 0 := w847821 z η hgen.2.1 (b 0) (hb 0).1 w055743
  have w029106 : aeval (w221072 z η w) (b 0) ≠ 0 := by
    intro h; apply w713276; rw [← hrep, h, map_zero]
  have hB := w125886 w592256 w710571 _ w029106
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (w221072 z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (w382541 z η w _) (hb 0).2.1
  have hr : Module.finrank (w215002 z η) w871030 ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (w221072 z η w) (b 0)).natDegree * Module.finrank (w215002 z η) w871030
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end w733392.E
