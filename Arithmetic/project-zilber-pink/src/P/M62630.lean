import Mathlib
import P.M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Polynomial

namespace w733392.G.w530636

open scoped IntermediateField.algebraAdjoinAdjoin

section w701427

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem w454708 (v : AddValuation K (WithTop ℤ))
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (c : κ) : 0 ≤ v (algebraMap κ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [w573381 c hc]

theorem w946165 (v : AddValuation K (WithTop ℤ)) (s : K)
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs : 0 ≤ v s) (p : κ[X]) :
    0 ≤ v (aeval s p) := by
  rw [aeval_eq_sum_range]
  refine AddValuation.map_le_sum v (fun i _ => ?_)
  rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (w454708 v w573381 _) (nsmul_nonneg hs _)

theorem w827728 (v : AddValuation K (WithTop ℤ)) (s : K)
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs : 0 ≤ v s) {x : K}
    (hx : x ∈ Algebra.adjoin κ {s}) : 0 ≤ v x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hx
  exact w946165 v s w573381 hs p

theorem v474436 (v : AddValuation K (WithTop ℤ)) (R : Subalgebra κ K)
    (hR : ∀ x ∈ R, 0 ≤ v x) {x : K} (hx : IsIntegral R x) : 0 ≤ v x := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨p, w527694, hp⟩ := hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hneg
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx0)
  have w532320 : k < 0 := by rw [← hk] at hneg; exact_mod_cast hneg
  have hsplit := w527694.as_sum
  rw [hsplit, eval₂_add, eval₂_X_pow, eval₂_finsetSum] at hp
  have heq : v (x ^ p.natDegree) = ((p.natDegree * k : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ← hk, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hlt : v (x ^ p.natDegree) < v (∑ i ∈ Finset.range p.natDegree,
      eval₂ (algebraMap R K) x (C (p.coeff i) * X ^ i)) := by
    rw [heq]
    apply AddValuation.map_lt_sum v WithTop.coe_ne_top
    intro i hi
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, AddValuation.map_mul, AddValuation.map_pow, ← hk]
    have h1 : 0 ≤ v (algebraMap R K (p.coeff i)) := hR _ (p.coeff i).2
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have h2 : ((p.natDegree * k : ℤ) : WithTop ℤ) < i • (k : WithTop ℤ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      have : (i : ℤ) < p.natDegree := by exact_mod_cast hi'
      exact_mod_cast (by nlinarith : (p.natDegree : ℤ) * k < i * k)
    calc _ < i • (k : WithTop ℤ) := h2
      _ ≤ _ := le_add_of_nonneg_left h1
  have := AddValuation.map_add_eq_of_lt_left v hlt
  rw [hp, AddValuation.map_zero, heq] at this
  exact WithTop.coe_ne_top this.symm

def w129029 {R : Type} [CommRing R] [Algebra R K] (v : AddValuation K (WithTop ℤ))
    (B : Subalgebra R K) (hB : ∀ x ∈ B, 0 ≤ v x) : Ideal B where
  carrier := {b | 0 < v (b : K)}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *
    exact lt_of_lt_of_le (lt_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' := fun c b hb => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [v.map_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left (hB _ c.2))

theorem w214462 {R : Type} [CommRing R] [Algebra R K] (v : AddValuation K (WithTop ℤ))
    (B : Subalgebra R K) (hB : ∀ x ∈ B, 0 ≤ v x) : (w129029 v B hB).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ (0 < v ((1 : B) : K))
    simp
  mem_or_mem' := fun {a b} hab => by
    change 0 < v ((a * b : B) : K) at hab
    change 0 < v (a : K) ∨ 0 < v (b : K)
    rw [Subalgebra.coe_mul, v.map_mul] at hab
    by_contra h
    push_neg at h
    have ha := le_antisymm h.1 (hB _ a.2)
    have hb := le_antisymm h.2 (hB _ b.2)
    rw [ha, hb] at hab
    simp at hab

end w701427

section Loc

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


theorem v807956 (A : Subalgebra κ K) [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] (v : AddValuation K (WithTop ℤ))
    (hA : ∀ x ∈ A, 0 ≤ v x) (t : K) (ht : IsIntegral A t) (w846707 : t ≠ 0) (w038255 : 0 < v t)
    (f : K) (hf : 0 ≤ v f) :
    ∃ u x : K, IsIntegral A u ∧ IsIntegral A x ∧ v u = 0 ∧ f * u = x := by
  set B := integralClosure A K with w332491
  have hB : ∀ x ∈ B, 0 ≤ v x := fun x hx => v474436 v A hA hx
  let q := w129029 v B hB
  haveI hq : q.IsPrime := w214462 v B hB
  have w190203 : q ≠ ⊥ := by
    intro h
    have hmem : (⟨t, ht⟩ : B) ∈ q := w038255
    rw [h, Ideal.mem_bot] at hmem
    exact w846707 (congrArg Subtype.val hmem)
  haveI : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B w190203 _
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap B K y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro h0
    apply y.2
    have hy0 : (y : B) = 0 := by
      apply Subtype.ext
      simpa using h0
    rw [hy0]
    exact q.zero_mem
  let φ : Localization.AtPrime q →+* K := IsLocalization.lift hunit
  have hφ : ∀ b : B, φ (algebraMap B _ b) = (b : K) := fun b => IsLocalization.lift_eq hunit b
  have hrep : ∀ c : Localization.AtPrime q, ∃ x : B, ∃ u : B, u ∉ q ∧ φ c * (u : K) = x := by
    intro c
    obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
    refine ⟨x, u, u.2, ?_⟩
    have h := congrArg φ (IsLocalization.mk'_spec (Localization.AtPrime q) x u)
    rwa [map_mul, hφ, hφ] at h
  have w961853 : ∀ u : B, u ∉ q → v (u : K) = 0 := fun u hu =>
    le_antisymm (not_lt.mp hu) (hB _ u.2)
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) f
  have hy0 : (y : K) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hy (Subtype.ext h0)
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap B (Localization.AtPrime q) x)
    (algebraMap B (Localization.AtPrime q) y)
  · have hc' := congrArg φ hc
    rw [map_mul, hφ, hφ] at hc'
    obtain ⟨x', u', hu', hx'⟩ := hrep c
    have hx0 : (x : K) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact hy0 hc'.symm
    have hφc : φ c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc'
      exact hy0 hc'.symm
    have key : algebraMap B K x / algebraMap B K y * (x' : K) = u' := by
      show (x : K) / y * x' = u'
      rw [← hx', ← hc']
      field_simp
    by_cases w845003 : x' ∈ q
    · exfalso
      have h1 : (0 : WithTop ℤ) < v (x' : K) := w845003
      have h2 := congrArg v key
      rw [v.map_mul, w961853 u' hu'] at h2
      have h3 : v (x' : K) ≤ v (algebraMap B K x / algebraMap B K y) + v (x' : K) :=
        le_add_of_nonneg_left hf
      rw [h2] at h3
      exact absurd (lt_of_lt_of_le h1 h3) (lt_irrefl _)
    · exact ⟨x', u', x'.2, u'.2,
        w961853 x' w845003, key⟩
  · have hc' := congrArg φ hc
    rw [map_mul, hφ, hφ] at hc'
    obtain ⟨x', u', hu', hx'⟩ := hrep c
    refine ⟨u', x', u'.2, x'.2,
      w961853 u' hu', ?_⟩
    show (x : K) / y * u' = x'
    rw [← hx', ← hc']
    field_simp

end Loc


section w879414

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem w114252 (a : WithTop ℤ) (k : ℤ) (h : a + (k : WithTop ℤ) = 0) :
    a = ((-k : ℤ) : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => simp at h
  | coe a =>
    have h' : a + k = 0 := by exact_mod_cast h
    have : a = -k := by omega
    rw [this]

theorem v201910 (v : AddValuation K (WithTop ℤ)) (D : Derivation ℤ K K) (μ : WithTop ℤ)
    (hc : ∀ c : κ, μ ≤ v (D (algebraMap κ K c))) {b : K} (hb : 0 ≤ v b) (G : κ[X]) :
    μ ≤ v (D (aeval b G) - aeval b (derivative G) * D b) := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have e : D (aeval b (P + Q)) - aeval b (derivative (P + Q)) * D b =
        (D (aeval b P) - aeval b (derivative P) * D b) +
          (D (aeval b Q) - aeval b (derivative Q) * D b) := by
      simp only [map_add]
      ring
    rw [e]
    exact v.map_le_add hP hQ
  | monomial n c =>
    have e : D (aeval b (monomial n c)) - aeval b (derivative (monomial n c)) * D b =
        b ^ n * D (algebraMap κ K c) := by
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
    rw [e, v.map_mul, v.map_pow]
    exact le_trans (hc c) (le_add_of_nonneg_left (nsmul_nonneg hb n))

theorem w071908 (v : AddValuation K (WithTop ℤ)) (D : Derivation ℤ K K)
    (h : ∀ b, 0 ≤ v b → D b = 0) : D = 0 := by
  ext f
  by_cases hf : 0 ≤ v f
  · simpa using h f hf
  · push_neg at hf
    have w029106 : f ≠ 0 := by
      rintro rfl
      simp at hf
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr w029106)
    have w532320 : k < 0 := by
      rw [← hk] at hf
      exact_mod_cast hf
    have hfi : 0 ≤ v f⁻¹ := by
      have e : v f⁻¹ + (k : WithTop ℤ) = 0 := by
        rw [hk, ← v.map_mul, inv_mul_cancel₀ w029106, v.map_one]
      rw [w114252 _ _ e]
      exact_mod_cast (by omega : (0 : ℤ) ≤ -k)
    have e := Derivation.leibniz_inv D f⁻¹
    rw [inv_inv, h _ hfi, smul_zero] at e
    simpa using e

theorem w500554 (A : Subalgebra κ K) {z : K} (hz : z ∈ A) : IsIntegral A z := by
  have := isIntegral_algebraMap (R := A) (A := K) (x := ⟨z, hz⟩)
  simpa using this

theorem bound (A : Subalgebra κ K) [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] [Module.Finite A (integralClosure A K)]
    (v : AddValuation K (WithTop ℤ)) (hA : ∀ x ∈ A, 0 ≤ v x)
    (hmul : ∀ T : Finset K, ∃ y : A, y ≠ 0 ∧ ∀ x ∈ T, IsIntegral A ((y : K) * x))
    (t : K) (ht : IsIntegral A t) (w846707 : t ≠ 0) (w038255 : 0 < v t)
    (d : Derivation ℤ K K) (c : K)
    (hd : ∀ a ∈ A, ∃ a1 ∈ A, ∃ a2 ∈ A, d a = a1 + a2 * c) :
    ∃ a0 : K, a0 ≠ 0 ∧ ∀ b : K, 0 ≤ v b → 0 ≤ v (a0 * d b) := by
  classical
  set B := integralClosure A K with w332491
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨y, hy0, hy⟩ := hmul (insert c (S.image fun g : B => d (g : K)))
  have hyI : IsIntegral A (y : K) := w500554 A y.2
  have w906234 : IsIntegral A ((y : K) * c) := hy _ (Finset.mem_insert_self _ _)
  have key : ∀ b : B, IsIntegral A ((y : K) * d b) := by
    intro b
    have hb : b ∈ Submodule.span A (S : Set B) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem g hg => exact hy _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg))
    | zero => simpa using (isIntegral_zero : IsIntegral A (0 : K))
    | add x z _ _ hx hz =>
      have e : ((x + z : B) : K) = (x : K) + z := rfl
      rw [e, map_add, mul_add]
      exact hx.add hz
    | smul a x _ hx =>
      obtain ⟨a1, w350689, a2, w158765, he⟩ := hd a a.2
      have hxB : IsIntegral A (x : K) := x.2
      have e : ((a • x : B) : K) = (a : K) * x := by
        rw [Algebra.smul_def]
        rfl
      rw [e, Derivation.leibniz, he]
      have e2 : (y : K) * ((a : K) • d x + (x : K) • (a1 + a2 * c)) =
          (a : K) * ((y : K) * d x) + x * ((y : K) * a1 + a2 * ((y : K) * c)) := by
        simp only [smul_eq_mul]
        ring
      rw [e2]
      exact ((w500554 A a.2).mul hx).add
        (hxB.mul ((hyI.mul (w500554 A w350689)).add ((w500554 A w158765).mul w906234)))
  refine ⟨y, fun h => hy0 (Subtype.ext h), fun b hb => ?_⟩
  obtain ⟨u, x, hu, hx, hvu, hbu⟩ := v807956 A v hA t ht w846707 w038255 b hb
  have hB : ∀ z : K, IsIntegral A z → 0 ≤ v z := fun z hz => v474436 v A hA hz
  have h1 := key ⟨x, hx⟩
  have h2 := key ⟨u, hu⟩
  simp only at h1 h2
  have e : (y : K) * d b * u = (y : K) * d x - b * ((y : K) * d u) := by
    rw [← hbu, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have h3 : 0 ≤ v ((y : K) * d b * u) := by
    rw [e]
    exact v.map_le_sub (hB _ h1) (by rw [v.map_mul]; exact add_nonneg hb (hB _ h2))
  rwa [v.map_mul, hvu, add_zero] at h3

end w879414

section w082910

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem w676900 (x : WithTop ℤ) (a b : ℤ) (h : x + (b : WithTop ℤ) = a) :
    x = ((a - b : ℤ) : WithTop ℤ) := by
  induction x using WithTop.recTopCoe with
  | top => simp at h
  | coe x =>
    have h' : x + b = a := by exact_mod_cast h
    have : x = a - b := by omega
    rw [this]

theorem v013988 (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) : ∃ k : ℤ, v x = k := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  exact ⟨k, hk.symm⟩

theorem v834441 (v : AddValuation K (WithTop ℤ)) {z w : K} {a b : ℤ} (hz : v z = a)
    (hw : v w = b) (hw0 : w ≠ 0) : v (z / w) = ((a - b : ℤ) : WithTop ℤ) := by
  apply w676900
  rw [← hw, ← v.map_mul, div_mul_cancel₀ _ hw0, hz]

theorem w302903 (F : IntermediateField κ K) [FiniteDimensional F K]
    (v : AddValuation K (WithTop ℤ)) (π : K) (hπ : v π = 1) :
    ∃ y : F, ∃ k : ℕ, 1 ≤ k ∧ k ≤ Module.finrank F K ∧ v (y : K) = ((k : ℤ) : WithTop ℤ) := by
  classical
  set n := Module.finrank F K
  let w : Fin (n + 1) → K := fun i => π ^ (i : ℕ)
  have w804191 : ¬ LinearIndependent F w := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    exact absurd this (lt_irrefl _)
  obtain ⟨g, hg, w674330, hi1⟩ := Fintype.not_linearIndependent_iff.mp w804191
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  let τ : Fin (n + 1) → K := fun i => (g i : K) * π ^ (i : ℕ)
  have hsum : ∑ i, τ i = 0 := by
    simpa [w, τ, Algebra.smul_def] using hg
  have w509497 : ∀ i, v (τ i) = v (g i : K) + (((i : ℕ) : ℤ) : WithTop ℤ) := by
    intro i
    simp only [τ]
    rw [v.map_mul, v.map_pow, hπ]
    congr 1
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have w551961 : ∀ i, g i ≠ 0 → τ i ≠ 0 := by
    intro i hi
    exact mul_ne_zero (by exact_mod_cast hi) (pow_ne_zero _ w452736)
  let T := Finset.univ.filter fun i => g i ≠ 0
  obtain ⟨i0, w821496, w159613⟩ := T.exists_min_image (fun i => v (τ i)) ⟨w674330, by simp [T, hi1]⟩
  have w802658 : g i0 ≠ 0 := (Finset.mem_filter.mp w821496).2
  have htwo : ∃ j, j ≠ i0 ∧ g j ≠ 0 ∧ v (τ j) = v (τ i0) := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ j ∈ Finset.univ.erase i0, v (τ i0) < v (τ j) := by
      intro j hj
      have hj0 := Finset.ne_of_mem_erase hj
      by_cases w163131 : g j = 0
      · have : τ j = 0 := by simp [τ, w163131]
        rw [this, v.map_zero]
        exact lt_top_iff_ne_top.mpr ((AddValuation.ne_top_iff v).mpr (w551961 i0 w802658))
      · exact lt_of_le_of_ne (w159613 j (by simp [T, w163131])) (hcon j hj0 w163131).symm
    have w220781 := v.map_lt_sum ((AddValuation.ne_top_iff v).mpr (w551961 i0 w802658)) hlt
    have e := v.map_add_eq_of_lt_left w220781
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0), hsum, v.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr (w551961 i0 w802658) e.symm
  obtain ⟨j, hji, hj0, w173450⟩ := htwo
  obtain ⟨a, ha⟩ := v013988 v (show (g i0 : K) ≠ 0 by exact_mod_cast w802658)
  obtain ⟨b, hb⟩ := v013988 v (show (g j : K) ≠ 0 by exact_mod_cast hj0)
  rw [w509497, w509497, ha, hb] at w173450
  have hab : b + ((j : ℕ) : ℤ) = a + ((i0 : ℕ) : ℤ) := by exact_mod_cast w173450
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
  have w660186 : (i0 : ℕ) ≤ n := Nat.lt_succ_iff.mp i0.2
  have w713276 : (j : ℕ) ≠ (i0 : ℕ) := fun h => hji (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne w713276 with h | h
  · refine ⟨g j / g i0, (i0 : ℕ) - j, by omega, by omega, ?_⟩
    rw [IntermediateField.coe_div, v834441 v hb ha (by exact_mod_cast w802658)]
    congr 1
    omega
  · refine ⟨g i0 / g j, (j : ℕ) - i0, by omega, by omega, ?_⟩
    rw [IntermediateField.coe_div, v834441 v ha hb (by exact_mod_cast hj0)]
    congr 1
    omega

theorem w611602 (s : K) (hs : Transcendental κ s) (v : AddValuation K (WithTop ℤ))
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs0 : 0 ≤ v s)
    (y : K) (hy : y ∈ IntermediateField.adjoin κ {s}) (k : ℤ) (hk : 0 < k)
    (hvy : v y = k) : ∃ p : κ[X], v (aeval s p) = k := by
  classical
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff κ y).mp hy
  have w713276 : ∀ P : κ[X], P ≠ 0 → aeval s P ≠ 0 := fun P hP h => hs ⟨P, hP, h⟩
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hvy
  have hG : gcd r q ≠ 0 := gcd_ne_zero_of_right hq
  have hr : r = gcd r q * (r / gcd r q) :=
    (EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left r q)).symm
  have hq' : q = gcd r q * (q / gcd r q) :=
    (EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right r q)).symm
  have hcop : IsCoprime (r / gcd r q) (q / gcd r q) := isCoprime_div_gcd_div_gcd hq
  set r' := r / gcd r q
  set q' := q / gcd r q
  have w944487 : q' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq'
    exact hq hq'
  have e : aeval s r / aeval s q = aeval s r' / aeval s q' := by
    have e1 : aeval s r = aeval s (gcd r q) * aeval s r' := by rw [← map_mul, ← hr]
    have e2 : aeval s q = aeval s (gcd r q) * aeval s q' := by rw [← map_mul, ← hq']
    rw [e1, e2, mul_div_mul_left _ _ (w713276 _ hG)]
  rw [e] at hvy
  obtain ⟨α, β, hαβ⟩ := hcop
  have h1 : aeval s α * aeval s r' + aeval s β * aeval s q' = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hαβ, map_one]
  have hsplit : v (aeval s r') = v (aeval s r' / aeval s q') + v (aeval s q') := by
    rw [← v.map_mul, div_mul_cancel₀ _ (w713276 _ w944487)]
  have w521169 : v (aeval s q') = 0 := by
    by_contra hne'
    have hpos : 0 < v (aeval s q') :=
      lt_of_le_of_ne (w946165 v s w573381 hs0 q') (Ne.symm hne')
    have w967578 : 0 < v (aeval s r') := by
      rw [hsplit, hvy]
      exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (by exact_mod_cast hk.le))
    have h2 : (0 : WithTop ℤ) < v (aeval s α * aeval s r' + aeval s β * aeval s q') := by
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
      · rw [v.map_mul]
        exact lt_of_lt_of_le w967578 (le_add_of_nonneg_left (w946165 v s w573381 hs0 α))
      · rw [v.map_mul]
        exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (w946165 v s w573381 hs0 β))
    rw [h1, v.map_one] at h2
    exact lt_irrefl _ h2
  exact ⟨r', by rw [hsplit, hvy, w521169, add_zero]⟩

end w082910

section w107477

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem w830900 (s : K) {z : K} (hz : z ∈ Algebra.adjoin κ {s}) :
    ∃ P : κ[X], aeval s P = z := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  exact (AlgHom.mem_range _).mp hz

theorem w641977 (P p : κ[X]) (hp : p.natDegree ≠ 0) :
    (P % p).natDegree < p.natDegree := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  by_cases h : P % p = 0
  · rw [h, natDegree_zero]
    exact Nat.pos_of_ne_zero hp
  · exact natDegree_lt_natDegree h (degree_mod_lt P hp0)

theorem w602579 (s : K) (v : AddValuation K (WithTop ℤ))
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs0 : 0 ≤ v s)
    [Module.Finite (Algebra.adjoin κ {s}) (integralClosure (Algebra.adjoin κ {s}) K)]
    (p : κ[X]) (hp1 : 1 ≤ v (aeval s p)) (hpdeg : p.natDegree ≠ 0)
    (x : K) (hx : IsIntegral (Algebra.adjoin κ {s}) x) :
    ∃ G : κ[X], G ≠ 0 ∧ 1 ≤ v (aeval x G) := by
  classical
  set A := Algebra.adjoin κ {s} with w948971
  set B := integralClosure A K with w332491
  have hA : ∀ z ∈ A, 0 ≤ v z := fun z hz => w827728 v s w573381 hs0 hz
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  set m := p.natDegree
  let w591434 : Finset K := (Finset.range m ×ˢ S).image fun w583643 => s ^ w583643.1 * (w583643.2 : K)
  let W : Submodule κ K := Submodule.span κ (w591434 : Set K)
  have w275956 : ∀ b : B, ∃ w ∈ W, ∃ z : K, 0 ≤ v z ∧ (b : K) = w + aeval s p * z := by
    intro b
    have hb : b ∈ Submodule.span A (S : Set B) := hS ▸ Submodule.mem_top
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hb
    have hP : ∀ g : B, ∃ P : κ[X], aeval s P = (f g : K) := by
      intro g
      exact w830900 s (f g).2
    choose P hP using hP
    refine ⟨∑ g ∈ S, aeval s (P g % p) * g, ?_, ∑ g ∈ S, aeval s (P g / p) * g, ?_, ?_⟩
    · refine Submodule.sum_mem _ (fun g hg => ?_)
      rw [aeval_eq_sum_range' (w641977 _ _ hpdeg), Finset.sum_mul]
      refine Submodule.sum_mem _ (fun i hi => ?_)
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [w591434, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(i, g), ⟨hi, hg⟩, rfl⟩
    · refine v.map_le_sum (fun g _ => ?_)
      rw [v.map_mul]
      exact add_nonneg (w946165 v s w573381 hs0 _) (v474436 v A hA g.2)
    · rw [← hf]
      have e : ((∑ g ∈ S, f g • g : B) : K) = ∑ g ∈ S, (f g : K) * g := by
        rw [AddSubmonoidClass.coe_finset_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Algebra.smul_def]
        rfl
      rw [e]
      have e2 : ∀ g, (f g : K) = aeval s (P g % p) + aeval s p * aeval s (P g / p) := by
        intro g
        rw [← hP g, ← map_mul, ← map_add, add_comm, EuclideanDomain.div_add_mod]
      simp only [e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  set N := Module.finrank κ W
  have w462571 : ∀ l : ℕ, IsIntegral A (x ^ l) := fun l => hx.pow l
  choose w w293587 z hz hxz using fun l : Fin (N + 1) => w275956 ⟨x ^ (l : ℕ), w462571 l⟩
  let w454046 : Fin (N + 1) → W := fun l => ⟨w l, w293587 l⟩
  have w804191 : ¬ LinearIndependent κ w454046 := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    exact absurd this (lt_irrefl _)
  obtain ⟨c, hc, w702372, w308160⟩ := Fintype.not_linearIndependent_iff.mp w804191
  have hc' : ∑ l, algebraMap κ K (c l) * w l = 0 := by
    have := congrArg Subtype.val hc
    simpa [w454046, Algebra.smul_def] using this
  refine ⟨∑ l, C (c l) * X ^ (l : ℕ), ?_, ?_⟩
  · intro h0
    apply w308160
    have := congrArg (fun G => coeff G (w702372 : ℕ)) h0
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single w702372] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h.symm)
    · simp
  · have e : aeval x (∑ l, C (c l) * X ^ (l : ℕ)) =
        aeval s p * ∑ l, algebraMap κ K (c l) * z l := by
      simp only [map_sum, map_mul, aeval_C, aeval_X_pow]
      have hx' : ∀ l : Fin (N + 1), x ^ (l : ℕ) = w l + aeval s p * z l := fun l => hxz l
      simp only [hx', mul_add, Finset.sum_add_distrib]
      rw [hc', zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, v.map_mul]
    refine le_trans hp1 (le_add_of_nonneg_right ?_)
    refine v.map_le_sum (fun l _ => ?_)
    rw [v.map_mul]
    exact add_nonneg (w454708 v w573381 _) (hz l)

theorem w815446 (a : WithTop ℤ) (h0 : 0 ≤ a) (h1 : a < 1) : a = 0 := by
  induction a using WithTop.recTopCoe with
  | top => simp at h1
  | coe k =>
    have w918091 : (0 : ℤ) ≤ k := by exact_mod_cast h0
    have w860464 : k < 1 := by exact_mod_cast h1
    have : k = 0 := by omega
    rw [this]
    rfl

theorem w903444 [CharZero κ] (v : AddValuation K (WithTop ℤ))
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) {x : K} (hx0 : 0 ≤ v x)
    (hex : ∃ G : κ[X], G ≠ 0 ∧ 1 ≤ v (aeval x G)) :
    ∃ G : κ[X], 1 ≤ v (aeval x G) ∧ v (aeval x (derivative G)) = 0 := by
  classical
  have hP : ∃ m, ∃ G : κ[X], G ≠ 0 ∧ G.natDegree = m ∧ 1 ≤ v (aeval x G) := by
    obtain ⟨G, hG, h⟩ := hex
    exact ⟨_, G, hG, rfl, h⟩
  obtain ⟨G, w736210, w944467, w417284⟩ := Nat.find_spec hP
  refine ⟨G, w417284, ?_⟩
  have w795580 : G.natDegree ≠ 0 := by
    intro h
    rw [natDegree_eq_zero] at h
    obtain ⟨c, rfl⟩ := h
    have hc : c ≠ 0 := by
      rintro rfl
      simp at w736210
    rw [aeval_C, w573381 c hc] at w417284
    exact absurd w417284 (by exact_mod_cast (by norm_num : ¬ ((1 : ℤ) ≤ 0)))
  have hD0 : derivative G ≠ 0 := fun h => w795580 (derivative_eq_zero.mp h)
  have hlt : (derivative G).natDegree < Nat.find hP := w944467 ▸ natDegree_derivative_lt w795580
  have hnot := Nat.find_min hP hlt
  push_neg at hnot
  exact w815446 _ (w946165 v x w573381 hx0 _) (hnot _ hD0 rfl)

end w107477

section w097166

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem w142062 (a : WithTop ℤ) (h : (1 : WithTop ℤ) ≤ 1 + a) : 0 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe k =>
    have h' : (1 : ℤ) ≤ 1 + k := by exact_mod_cast h
    exact_mod_cast (by omega : (0 : ℤ) ≤ k)

theorem w367835 (μ : ℤ) (a : WithTop ℤ) (h : (μ : WithTop ℤ) < a) :
    ((μ + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe k =>
    have h' : μ < k := by exact_mod_cast h
    exact_mod_cast (by omega : μ + 1 ≤ k)

theorem w016736 (v : AddValuation K (WithTop ℤ)) {x y : K} {a b : ℤ}
    (h1 : (a : WithTop ℤ) ≤ v x) (h2 : (b : WithTop ℤ) ≤ v y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ v (x * y) := by
  rw [v.map_mul, WithTop.coe_add]
  exact add_le_add h1 h2

theorem w575208 (v : AddValuation K (WithTop ℤ)) {x : K} {a b : ℤ} (hab : a ≤ b)
    (h : (b : WithTop ℤ) ≤ v x) : (a : WithTop ℤ) ≤ v x :=
  le_trans (by exact_mod_cast hab) h

theorem v855644 (v : AddValuation K (WithTop ℤ)) {π : K} (hπ : v π = 1) (m : ℕ) :
    v (π ^ m) = ((m : ℤ) : WithTop ℤ) := by
  rw [v.map_pow, hπ, ← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]

theorem v467982 (A : Subalgebra κ K) [IsDedekindDomain (integralClosure A K)]
    [IsFractionRing (integralClosure A K) K] (v : AddValuation K (WithTop ℤ))
    (hA : ∀ x ∈ A, 0 ≤ v x) (t : K) (ht : IsIntegral A t) (w846707 : t ≠ 0) (w038255 : 0 < v t)
    (hres : ∀ x : K, IsIntegral A x →
      ∃ G : κ[X], 1 ≤ v (aeval x G) ∧ v (aeval x (derivative G)) = 0)
    (π : K) (hπ : v π = 1) (D : Derivation ℤ K K) (μ : ℤ)
    (h0 : ∀ b, 0 ≤ v b → (μ : WithTop ℤ) ≤ v (D b))
    (hc : ∀ c : κ, ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D (algebraMap κ K c)))
    (w372603 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D π)) :
    ∀ b, 0 ≤ v b → ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D b) := by
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hint : ∀ x : K, IsIntegral A x → ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D x) := by
    intro x hx
    have hx0 := v474436 v A hA hx
    obtain ⟨G, w417284, hG'⟩ := hres x hx
    have hg : aeval x G = π * (aeval x G / π) := by field_simp
    have hc0 : 0 ≤ v (aeval x G / π) := by
      apply w142062
      have e : v (aeval x G) = 1 + v (aeval x G / π) := by rw [← hπ, ← v.map_mul, ← hg]
      rw [← e]
      exact w417284
    have w105040 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D (aeval x G)) := by
      rw [hg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_le_add ?_ ?_
      · have := w016736 v (a := 1) (b := μ) (by rw [hπ]; rfl) (h0 _ hc0)
        rwa [add_comm] at this
      · rw [v.map_mul]
        exact le_trans w372603 (le_add_of_nonneg_left hc0)
    have w724196 := v201910 v D _ hc hx0 G
    have w728137 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (aeval x (derivative G) * D x) := by
      have e : aeval x (derivative G) * D x =
          D (aeval x G) - (D (aeval x G) - aeval x (derivative G) * D x) := by ring
      rw [e]
      exact v.map_le_sub w105040 w724196
    rwa [v.map_mul, hG', zero_add] at w728137
  intro b hb
  obtain ⟨u, x, hu, hx, hvu, hbu⟩ := v807956 A v hA t ht w846707 w038255 b hb
  have e : D b * u = D x - b * D u := by
    rw [← hbu, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  have h3 : ((μ + 1 : ℤ) : WithTop ℤ) ≤ v (D b * u) := by
    rw [e]
    refine v.map_le_sub (hint x hx) ?_
    rw [v.map_mul]
    exact le_trans (hint u hu) (le_add_of_nonneg_left hb)
  rwa [v.map_mul, hvu, add_zero] at h3

theorem v413367 (v : AddValuation K (WithTop ℤ)) (d : Derivation ℤ K K) (a0 : K)
    (ha0 : a0 ≠ 0) (w700477 : ∀ b, 0 ≤ v b → 0 ≤ v (a0 * d b)) (w277002 : K) (w055743 : 0 ≤ v w277002)
    (w579870 : d w277002 ≠ 0) :
    ∃ w747348 : K, ∃ μ : ℤ, 0 ≤ v w747348 ∧ v (d w747348) = (μ : WithTop ℤ) ∧
      ∀ b, 0 ≤ v b → (μ : WithTop ℤ) ≤ v (d b) := by
  obtain ⟨m, hm⟩ := v013988 v ha0
  have hP : ∃ z : ℤ, ∃ b, 0 ≤ v b ∧ v (d b) = z := by
    obtain ⟨z, hz⟩ := v013988 v w579870
    exact ⟨z, w277002, w055743, hz⟩
  have hbdd : ∃ lb : ℤ, ∀ z : ℤ, (∃ b, 0 ≤ v b ∧ v (d b) = z) → lb ≤ z := by
    refine ⟨-m, fun z ⟨b, hb, hz⟩ => ?_⟩
    have h := w700477 b hb
    rw [v.map_mul, hm, hz] at h
    have h' : (0 : ℤ) ≤ m + z := by exact_mod_cast h
    omega
  obtain ⟨μ, ⟨w747348, hb1, hμ⟩, w159613⟩ := Int.exists_least_of_bdd hbdd hP
  refine ⟨w747348, μ, hb1, hμ, fun b hb => ?_⟩
  by_cases hdb : d b = 0
  · rw [hdb, v.map_zero]
    exact le_top
  · obtain ⟨z, hz⟩ := v013988 v hdb
    rw [hz]
    exact_mod_cast w159613 z ⟨b, hb, hz⟩

theorem v563462 (v : AddValuation K (WithTop ℤ)) (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0)
    (d : Derivation ℤ K K) (π : K) (hπ : v π = 1) (lam : ℤ)
    (hO : ∀ b, 0 ≤ v b → (lam : WithTop ℤ) ≤ v (d b)) :
    ∀ f : K, ∀ a : ℤ, v f = a → ((a - 1 + lam : ℤ) : WithTop ℤ) ≤ v (d f) := by
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have hnn : ∀ (f : K) (m : ℕ), v f = ((m : ℤ) : WithTop ℤ) →
      (((m : ℤ) - 1 + lam : ℤ) : WithTop ℤ) ≤ v (d f) := by
    intro f m hf
    have w029106 : f ≠ 0 := by
      rintro rfl
      simp at hf
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine w575208 v (by omega) (hO f ?_)
      rw [hf]
      rfl
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hu : v (f / π ^ (m' + 1)) = 0 := by
      rw [v834441 v hf (v855644 v hπ _) (pow_ne_zero _ w452736), sub_self]
      rfl
    have hfe : f = π ^ (m' + 1) * (f / π ^ (m' + 1)) := by field_simp
    rw [hfe, Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    refine v.map_le_add ?_ ?_
    · have h1 := w016736 v (a := ((m' + 1 : ℕ) : ℤ)) (b := lam)
        (le_of_eq (v855644 v hπ _).symm) (hO _ (le_of_eq hu.symm))
      exact w575208 v (by omega) h1
    · have w083233 : (0 : WithTop ℤ) ≤ v (((m' + 1 : ℕ) : K)) := by
        rw [← map_natCast (algebraMap κ K)]
        by_cases h : ((m' + 1 : ℕ) : κ) = 0
        · rw [h, map_zero, v.map_zero]
          exact le_top
        · rw [w573381 _ h]
      have h1 := w016736 v (a := (m' : ℤ)) (b := lam)
        (le_of_eq (v855644 v hπ _).symm) (hO π (by rw [hπ]; exact zero_le_one))
      have h2 := w016736 v (a := 0) (b := (m' : ℤ) + lam) (by exact_mod_cast w083233) h1
      have h3 := w016736 v (a := 0) (b := 0 + ((m' : ℤ) + lam)) (le_of_eq hu.symm) h2
      exact w575208 v (by push_cast; omega) h3
  intro f a hf
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    exact hnn f m hf
  · have w029106 : f ≠ 0 := by
      rintro rfl
      simp at hf
    have hfi : v f⁻¹ = (((-a).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      have h := w676900 (v f⁻¹) 0 a (by
        rw [← hf, ← v.map_mul, inv_mul_cancel₀ w029106, v.map_one]
        rfl)
      rw [h]
      simp
    have h1 := hnn f⁻¹ _ hfi
    have e := Derivation.leibniz_inv d f⁻¹
    rw [inv_inv] at e
    rw [e, smul_eq_mul]
    have h2 : (((2 * a : ℤ)) : WithTop ℤ) ≤ v (-(f ^ 2)) := by
      rw [v.map_neg, v.map_pow, hf, ← WithTop.coe_nsmul, nsmul_eq_mul]
      push_cast
      rfl
    have h3 := w016736 v h2 h1
    exact w575208 v (by rw [Int.toNat_of_nonneg (by omega)]; omega) h3

end w097166

section w142320

theorem w175380 (a c : WithTop ℤ) (j : ℤ) (e : a + (j : WithTop ℤ) = 1 + c)
    (h : (j : WithTop ℤ) ≤ c) : 1 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe a =>
    induction c using WithTop.recTopCoe with
    | top => simp at e
    | coe c =>
      have e' : a + j = 1 + c := by exact_mod_cast e
      have h' : j ≤ c := by exact_mod_cast h
      exact_mod_cast (by omega : (1 : ℤ) ≤ a)

theorem w513242 (a n : ℤ) (c : WithTop ℤ) (h : ((a - 1 + (1 - n) : ℤ) : WithTop ℤ) ≤ c) :
    (a : WithTop ℤ) ≤ c + (n : WithTop ℤ) := by
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe c =>
    have h' : a - 1 + (1 - n) ≤ c := by exact_mod_cast h
    exact_mod_cast (by omega : a ≤ c + n)

theorem w370779 {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K)
    (hs : Transcendental κ s) (hfin : FiniteDimensional (IntermediateField.adjoin κ {s}) K) :
    IsDedekindDomain (integralClosure (Algebra.adjoin κ {s}) K) ∧
    IsFractionRing (integralClosure (Algebra.adjoin κ {s}) K) K ∧
    Module.Finite (Algebra.adjoin κ {s}) (integralClosure (Algebra.adjoin κ {s}) K) ∧
    ∀ T : Finset K, ∃ y : Algebra.adjoin κ {s}, y ≠ 0 ∧
      ∀ x ∈ T, IsIntegral (Algebra.adjoin κ {s}) ((y : K) * x) := by
  have e := Polynomial.algEquivOfTranscendental κ s hs
  have : IsPrincipalIdealRing (Algebra.adjoin κ {s}) :=
    IsPrincipalIdealRing.of_surjective e.toRingEquiv.toRingHom e.surjective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  have : CharZero (IntermediateField.adjoin κ {s}) :=
    charZero_of_injective_algebraMap (algebraMap κ (IntermediateField.adjoin κ {s})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin κ {s}) K := inferInstance
  refine ⟨integralClosure.isDedekindDomain (Algebra.adjoin κ {s})
      (IntermediateField.adjoin κ {s}) K,
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin κ {s})
      (K := IntermediateField.adjoin κ {s}) (L := K),
    IsIntegralClosure.finite (Algebra.adjoin κ {s}) (IntermediateField.adjoin κ {s}) K
      (integralClosure (Algebra.adjoin κ {s}) K), fun T => ?_⟩
  obtain ⟨y, hy, h⟩ := exists_integral_multiples (A := Algebra.adjoin κ {s})
    (K := IntermediateField.adjoin κ {s}) (L := K) T
  refine ⟨y, hy, fun x hx => ?_⟩
  have h' := h x hx
  rw [Algebra.smul_def] at h'
  exact h'

theorem v927822 {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K)
    (hs : Transcendental κ s) (hfin : FiniteDimensional (IntermediateField.adjoin κ {s}) K)
    (v : AddValuation K (WithTop ℤ)) (π : K)
    (w573381 : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) (hs0 : 0 ≤ v s) (hπ : v π = 1) :
    ∃ p : κ[X], ∃ k : ℕ, 1 ≤ k ∧ k ≤ Module.finrank (IntermediateField.adjoin κ {s}) K ∧
      v (aeval s p) = ((k : ℤ) : WithTop ℤ) ∧
      ∀ x : K, IsIntegral (Algebra.adjoin κ {s}) x →
        ∃ G : κ[X], 1 ≤ v (aeval x G) ∧ v (aeval x (derivative G)) = 0 := by
  obtain ⟨_, _, w351264, _⟩ := w370779 s hs hfin
  obtain ⟨y, k, w578897, w999132, hyv⟩ := w302903 (IntermediateField.adjoin κ {s}) v π hπ
  obtain ⟨p, hp⟩ := w611602 s hs v w573381 hs0 y y.2 k (by omega) hyv
  refine ⟨p, k, w578897, w999132, hp, fun x hx => ?_⟩
  have hpdeg : p.natDegree ≠ 0 := by
    intro h
    rw [natDegree_eq_zero] at h
    obtain ⟨c, rfl⟩ := h
    rw [aeval_C] at hp
    by_cases hc : c = 0
    · rw [hc, map_zero, v.map_zero] at hp
      exact WithTop.top_ne_coe hp
    · rw [w573381 c hc] at hp
      have h0 : (0 : ℤ) = k := by exact_mod_cast hp
      omega
  have hp1 : 1 ≤ v (aeval s p) := by
    rw [hp]
    exact_mod_cast w578897
  have hA : ∀ z ∈ Algebra.adjoin κ {s}, 0 ≤ v z := fun z hz => w827728 v s w573381 hs0 hz
  exact w903444 v w573381 (v474436 v _ hA hx) (w602579 s v w573381 hs0 p hp1 hpdeg x hx)

end w142320

end w733392.G.w530636

namespace w733392.G

open Polynomial

theorem w297170 : w733392.G.w462054 := by
  intro κ K _ _ _ _ s hs hfin v π w107972 d w826431 w579870
  obtain ⟨w573381, hs0, hπ⟩ := w107972
  obtain ⟨w673464, hfr, w351264, hmul⟩ := w530636.w370779 s hs hfin
  obtain ⟨p, k, w578897, w999132, hpk, hres⟩ := w530636.v927822 s hs hfin v π w573381 hs0 hπ
  have hA : ∀ x ∈ Algebra.adjoin κ {s}, 0 ≤ v x := fun x hx => w530636.w827728 v s w573381 hs0 hx
  have w846707 : aeval s p ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hpk
    exact WithTop.top_ne_coe hpk
  have w038255 : 0 < v (aeval s p) := by
    rw [hpk]
    exact_mod_cast (by omega : (0 : ℤ) < k)
  have w299284 : IsIntegral (Algebra.adjoin κ {s}) (aeval s p) :=
    w530636.w500554 _ (aeval_mem_adjoin_singleton κ s)
  have w331701 : ∀ P : κ[X], d (aeval s P) = aeval s (derivative P) * d s := by
    intro P
    have h := w530636.v201910 v d ⊤ (fun c => by rw [w826431 c, v.map_zero]) hs0 P
    rw [top_le_iff, AddValuation.top_iff] at h
    exact sub_eq_zero.mp h
  obtain ⟨a0, ha0, w700477⟩ := w530636.bound _ v hA hmul (aeval s p) w299284 w846707 w038255 d (d s) (by
    intro a ha
    obtain ⟨P, rfl⟩ := w530636.w830900 s ha
    exact ⟨0, Subalgebra.zero_mem _, aeval s (derivative P), aeval_mem_adjoin_singleton κ s,
      by rw [w331701, zero_add]⟩)
  have hex : ∃ w277002, 0 ≤ v w277002 ∧ d w277002 ≠ 0 := by
    by_contra h
    push_neg at h
    exact w579870 (w530636.w071908 v d h)
  obtain ⟨w277002, w055743, w377502⟩ := hex
  obtain ⟨w747348, μ, hb1, hμ, w159613⟩ := w530636.v413367 v d a0 ha0 w700477 w277002 w055743 w377502
  have w529472 : v (d π) ≤ (μ : WithTop ℤ) := by
    by_contra hlt
    push_neg at hlt
    have h := w530636.v467982 _ v hA (aeval s p) w299284 w846707 w038255 hres π hπ d μ w159613
      (fun c => by rw [w826431 c, v.map_zero]; exact le_top) (w530636.w367835 μ _ hlt) w747348 hb1
    rw [hμ] at h
    have h' : μ + 1 ≤ μ := by exact_mod_cast h
    omega
  have w265341 : d π ≠ 0 := by
    intro h
    rw [h, v.map_zero] at w529472
    exact WithTop.coe_ne_top (top_le_iff.mp w529472)
  refine ⟨div_mul_cancel₀ π w265341, fun g hg => ?_⟩
  obtain ⟨j, hj⟩ := w530636.v013988 v w265341
  have e : v (π / d π * d g) + ((j : ℤ) : WithTop ℤ) = 1 + v (d g) := by
    rw [← hj, ← v.map_mul, show π / d π * d g * d π = π * d g by field_simp, v.map_mul, hπ]
  have h2 : ((j : ℤ) : WithTop ℤ) ≤ v (d g) := hj ▸ le_trans w529472 (w159613 g hg)
  exact w530636.w175380 _ _ j e h2

theorem w972135 : w733392.G.w184018 := by
  intro κ K _ _ _ _ s hs hfin v π w107972 d hpres f
  obtain ⟨w573381, hs0, hπ⟩ := w107972
  obtain ⟨w673464, hfr, w351264, hmul⟩ := w530636.w370779 s hs hfin
  obtain ⟨p, k, w578897, w999132, hpk, hres⟩ := w530636.v927822 s hs hfin v π w573381 hs0 hπ
  have hA : ∀ x ∈ Algebra.adjoin κ {s}, 0 ≤ v x := fun x hx => w530636.w827728 v s w573381 hs0 hx
  have w846707 : aeval s p ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hpk
    exact WithTop.top_ne_coe hpk
  have w038255 : 0 < v (aeval s p) := by
    rw [hpk]
    exact_mod_cast (by omega : (0 : ℤ) < k)
  have w299284 : IsIntegral (Algebra.adjoin κ {s}) (aeval s p) :=
    w530636.w500554 _ (aeval_mem_adjoin_singleton κ s)
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp at hπ
  have w143579 : ∀ P : κ[X], 0 ≤ v (d (aeval s P)) := by
    intro P
    obtain ⟨Q, hQ⟩ := hpres P
    rw [hQ]
    exact w530636.w946165 v s w573381 hs0 Q
  have w826431 : ∀ c : κ, 0 ≤ v (d (algebraMap κ K c)) := by
    intro c
    have h := w143579 (C c)
    rwa [aeval_C] at h
  obtain ⟨a0, ha0, w700477⟩ := w530636.bound _ v hA hmul (aeval s p) w299284 w846707 w038255 d 0 (by
    intro a ha
    obtain ⟨P, rfl⟩ := w530636.w830900 s ha
    obtain ⟨Q, hQ⟩ := hpres P
    exact ⟨aeval s Q, aeval_mem_adjoin_singleton κ s, 0, Subalgebra.zero_mem _,
      by rw [hQ, zero_mul, add_zero]⟩)
  set n := Module.finrank (IntermediateField.adjoin κ {s}) K with hn
  have w062250 : ∀ b, 0 ≤ v b → (((1 : ℤ) - n : ℤ) : WithTop ℤ) ≤ v (d b) := by
    by_cases hex : ∃ w277002, 0 ≤ v w277002 ∧ d w277002 ≠ 0
    swap
    · push_neg at hex
      intro b hb
      rw [hex b hb, v.map_zero]
      exact le_top
    obtain ⟨w277002, w055743, w377502⟩ := hex
    obtain ⟨w747348, μ, hb1, hμ, w159613⟩ := w530636.v413367 v d a0 ha0 w700477 w277002 w055743 w377502
    by_cases w441133 : (1 : ℤ) - n ≤ μ
    · intro b hb
      exact w530636.w575208 v w441133 (w159613 b hb)
    exfalso
    push_neg at w441133
    have w529472 : v (d π) ≤ (μ : WithTop ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h := w530636.v467982 _ v hA (aeval s p) w299284 w846707 w038255 hres π hπ d μ w159613
        (fun c => le_trans (by exact_mod_cast (by omega : μ + 1 ≤ 0)) (w826431 c))
        (w530636.w367835 μ _ hlt) w747348 hb1
      rw [hμ] at h
      have h' : μ + 1 ≤ μ := by exact_mod_cast h
      omega
    have w165953 : v (d π) = μ := le_antisymm w529472 (w159613 π (by rw [hπ]; exact zero_le_one))
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hu : v (aeval s p / π ^ (k' + 1)) = 0 := by
      rw [w530636.v834441 v hpk (w530636.v855644 v hπ _) (pow_ne_zero _ w452736), sub_self]
      rfl
    have hte : aeval s p = π ^ (k' + 1) * (aeval s p / π ^ (k' + 1)) := by field_simp
    have hdt : d (aeval s p) = π ^ (k' + 1) * d (aeval s p / π ^ (k' + 1)) +
        aeval s p / π ^ (k' + 1) * (((k' + 1 : ℕ) : K) * (π ^ k' * d π)) := by
      conv_lhs => rw [hte]
      rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
      simp only [smul_eq_mul, nsmul_eq_mul]
    have w083233 : v (((k' + 1 : ℕ) : K)) = 0 := by
      rw [← map_natCast (algebraMap κ K)]
      exact w573381 _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k'))
    have hX1 : v (aeval s p / π ^ (k' + 1) * (((k' + 1 : ℕ) : K) * (π ^ k' * d π))) =
        (((k' : ℤ) + μ : ℤ) : WithTop ℤ) := by
      rw [v.map_mul, v.map_mul, v.map_mul, hu, w083233, w530636.v855644 v hπ, w165953, zero_add,
        zero_add]
      rfl
    have hX2 : ((((k' + 1 : ℕ) : ℤ) + μ : ℤ) : WithTop ℤ) ≤
        v (π ^ (k' + 1) * d (aeval s p / π ^ (k' + 1))) :=
      w530636.w016736 v (le_of_eq (w530636.v855644 v hπ _).symm) (w159613 _ (le_of_eq hu.symm))
    have hlt : v (aeval s p / π ^ (k' + 1) * (((k' + 1 : ℕ) : K) * (π ^ k' * d π))) <
        v (π ^ (k' + 1) * d (aeval s p / π ^ (k' + 1))) := by
      rw [hX1]
      refine lt_of_lt_of_le ?_ hX2
      exact_mod_cast (by push_cast; omega : (k' : ℤ) + μ < ((k' + 1 : ℕ) : ℤ) + μ)
    have w109399 := v.map_add_eq_of_lt_right hlt
    rw [← hdt, hX1] at w109399
    have h0 := w143579 p
    rw [w109399] at h0
    have w918091 : (0 : ℤ) ≤ k' + μ := by exact_mod_cast h0
    omega
  by_cases w029106 : f = 0
  · rw [w029106, v.map_zero, map_zero, v.map_zero]
    simp
  obtain ⟨a, ha⟩ := w530636.v013988 v w029106
  have h := w530636.v563462 v w573381 d π hπ (1 - n) w062250 f a ha
  rw [ha]
  exact w530636.w513242 a n _ h

end w733392.G

