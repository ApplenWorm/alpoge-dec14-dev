import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w306959

variable {k : Type} [Field k]

theorem w533505 {s : k⸨X⸩} {m : ℤ} (hm : s.coeff m ≠ 0) (hlt : ∀ n < m, s.coeff n = 0) :
    s.order = m := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  rw [not_le] at h
  exact hs (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

theorem w930709 {s : k⸨X⸩} (hs : ∀ n ≤ 0, s.coeff n = 0) : s = 0 ∨ 1 ≤ s.order := by
  by_cases h : s = 0
  · exact Or.inl h
  · right
    by_contra h'
    rw [not_le] at h'
    exact h (HahnSeries.coeff_order_eq_zero.1 (hs _ (by omega)))

theorem w338082 (q : k[X]) (n : ℤ) :
    (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff n =
      if n ≤ 0 then q.coeff (-n).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i r =>
    rw [aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, coeff_monomial]
    simp only [smul_neg, nsmul_eq_mul, mul_one, one_pow, smul_eq_mul]
    by_cases h1 : n = -(i : ℤ)
    · subst h1
      simp
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : n ≤ 0
      · have h3 : i ≠ (-n).toNat := by omega
        simp [h2, h3]
      · simp [h2]

theorem w330794 {q : k[X]} (hq : q ≠ 0) :
    aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q ≠ 0 ∧
      (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).order = -(q.natDegree : ℤ) := by
  have hc : (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff (-(q.natDegree : ℤ)) ≠ 0 := by
    have h0 : -(q.natDegree : ℤ) ≤ 0 := by omega
    simp only [w338082, h0, ↓reduceIte]
    simpa using hq
  refine ⟨fun h => by rw [h] at hc; simp at hc, w533505 hc fun n hn => ?_⟩
  rw [w338082]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem w921459 (s : k⸨X⸩) (M : ℕ) (hs : ∀ n < -(M : ℤ), s.coeff n = 0) :
    ∃ P : k[X], ∀ n ≤ 0, (s - aeval (HahnSeries.single (-1 : ℤ) (1 : k)) P).coeff n = 0 := by
  refine ⟨∑ i ∈ Finset.range (M + 1), monomial i (s.coeff (-(i : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, w338082, finsetSum_coeff]
  simp only [hn, ↓reduceIte, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [this, sub_self]
  · rw [Finset.mem_range] at h
    rw [hs n (by omega), sub_zero]

theorem w136701 {a b : k⸨X⸩} (ha : ∀ n < 0, a.coeff n = 0) (hb : b ≠ 0) (hbo : b.order < 0) :
    (a + b).order = b.order := by
  refine w533505 ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, ha _ hbo, zero_add]
    exact mt HahnSeries.coeff_order_eq_zero.1 hb
  · rw [HahnSeries.coeff_add, ha _ (by omega), HahnSeries.coeff_eq_zero_of_lt_order hn, add_zero]

def v479103 : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

def w122141 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (v479103 (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : j f ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j.toRingHom f⁻¹).order
      change 0 ≤ (j f⁻¹).order
      rw [map_inv₀]
      have := HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
      omega

theorem w146541 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    f ∈ w122141 j ↔ 0 ≤ (j f).order := Iff.rfl

end w306959

theorem w189281 : w563120 := by
  intro E w831843 w715738 rev k K _ _ _ _ g G x y hG hH
  classical
  obtain ⟨h2, hsep, w795580, c, hc⟩ := id hG
  have w736210 : G ≠ 0 := by
    rintro rfl
    simp at w795580
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, leadingCoeff_eq_zero] at hc
    exact w736210 hc
  have w372449 : 0 < G.natDegree := by omega
  obtain ⟨w389756, w842912, w921091⟩ := rev k K g G hG
  have w837062 := w921091 x y hH
  have w000881 : (reflect (2 * g + 2) G).eval 0 = c * c := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega), Nat.sub_zero, ← w795580, ← hc]
    rfl
  obtain ⟨jp, w129828, w494671, w753893, -⟩ :=
    w715738 k K _ _ _ h2 w389756 w842912 w837062 0 c hc0 (by rw [w000881]; ring)
  obtain ⟨w874362, w755714, w353518, w833174, -⟩ :=
    w715738 k K _ _ _ h2 w389756 w842912 w837062 0 (-c) (neg_ne_zero.mpr hc0) (by rw [w000881]; ring)
  set T : k⸨X⸩ := HahnSeries.single (-1 : ℤ) 1 with hT
  have hx0 : x ≠ 0 := fun h => hH.1 (h ▸ isAlgebraic_zero)
  have w836543 : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) * T = 1 := by
    rw [hT, HahnSeries.single_mul_single]
    simp
  have jx : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 → j x = T := by
    intro j hj
    rw [map_zero, zero_add] at hj
    have h1 : j x * j x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rw [hj] at h1
    calc j x = j x * (HahnSeries.single 1 1 * T) := by rw [w836543, mul_one]
      _ = T := by rw [← mul_assoc, h1, one_mul]
  have w768139 := jx jp w129828
  have w943322 := jx w874362 w755714
  have w628399 : ∀ j : K →ₐ[k] k⸨X⸩, j x = T → ∀ p : k[X], j (aeval x p) = aeval T p := by
    intro j h p
    rw [← Polynomial.aeval_algHom_apply, h]
  set y' := y / x ^ (g + 1) with hy'
  have w315725 : y = x ^ (g + 1) * y' := by
    rw [hy']
    field_simp
  have hsq : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 →
      j y' ^ 2 = aeval (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) (reflect (2 * g + 2) G) := by
    intro j hj
    rw [← map_pow, w837062.2.1, ← Polynomial.aeval_algHom_apply, hj, map_zero, zero_add]
  have w527694 : jp y' = -w874362 y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq jp w129828).trans (hsq w874362 w755714).symm) with h | h
    · exfalso
      have h' := congrArg (fun s : k⸨X⸩ => s.coeff 0) h
      simp only [w753893, w833174] at h'
      have w957186 : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp w957186 with h3 | h3
      · exact h2 h3
      · exact hc0 h3
    · exact h
  have w587824 : w874362 y = T ^ (g + 1) * w874362 y' := by rw [w315725, map_mul, map_pow, w943322]
  have w567805 : jp y = -w874362 y := by rw [w587824, w315725, map_mul, map_pow, w768139, w527694, mul_neg]
  have w804663 : w874362 y' ≠ 0 := by
    intro h
    rw [h] at w833174
    simp only [HahnSeries.coeff_zero] at w833174
    exact hc0 (neg_eq_zero.mp w833174.symm)
  have w404670 : T ≠ 0 := by simp [hT]
  have w132871 : T.order = -1 := HahnSeries.order_single one_ne_zero
  have w732630 : w874362 y ≠ 0 := by
    rw [w587824]
    exact mul_ne_zero (pow_ne_zero _ w404670) w804663
  have w132073 : (w874362 y).order = -((g : ℤ) + 1) := by
    rw [w587824, HahnSeries.order_mul (pow_ne_zero _ w404670) w804663, HahnSeries.order_pow, w132871, w353518]
    simp
  have w980286 : Function.Injective w874362 := w874362.toRingHom.injective
  have w289021 : Function.Injective jp := jp.toRingHom.injective
  obtain ⟨-, -, hrep⟩ := w831843 k K G x y h2 hsep w372449 hH
  let S := Algebra.adjoin k {x}
  let IC := integralClosure S K
  let V := w306959.w122141 w874362
  let w227577 : Subalgebra k K :=
    { toSubsemiring := V.toSubring.toSubsemiring
      algebraMap_mem' := fun a => by
        show 0 ≤ (w874362 (algebraMap k K a)).order
        rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] }
  let R : Subalgebra k K := IC.restrictScalars k ⊓ w227577
  have w130204 : ∀ f, f ∈ R ↔ IsIntegral S f ∧ 0 ≤ (w874362 f).order := fun f => Iff.rfl
  have w277108 : ∀ p q : k[X], w874362 (aeval x p + aeval x q * y) = aeval T p + aeval T q * w874362 y := by
    intro p q
    rw [map_add, map_mul, w628399 w874362 w943322, w628399 w874362 w943322]
  have w242354 : ∀ p q : k[X], jp (aeval x p + aeval x q * y) =
      w874362 (aeval x p + aeval x q * y) + HahnSeries.C (-2 : k) * (aeval T q * w874362 y) := by
    intro p q
    rw [w277108, map_add, map_mul, w628399 jp w768139, w628399 jp w768139, w567805]
    simp only [map_neg, map_ofNat]
    ring
  have hC : (HahnSeries.C (-2 : k) : k⸨X⸩) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff _ HahnSeries.C_injective, neg_eq_zero] at h
    exact h2 h
  have w974109 : ∀ p q : k[X], q ≠ 0 → 0 ≤ (w874362 (aeval x p + aeval x q * y)).order →
      (jp (aeval x p + aeval x q * y)).order = -((q.natDegree : ℤ) + g + 1) := by
    intro p q hq hV
    obtain ⟨w307765, hQ⟩ := w306959.w330794 hq
    have hB0 : HahnSeries.C (-2 : k) * (aeval T q * w874362 y) ≠ 0 :=
      mul_ne_zero hC (mul_ne_zero w307765 w732630)
    have w020163 : (HahnSeries.C (-2 : k) * (aeval T q * w874362 y)).order =
        -((q.natDegree : ℤ) + g + 1) := by
      rw [HahnSeries.order_mul hC (mul_ne_zero w307765 w732630), HahnSeries.order_mul w307765 w732630,
        HahnSeries.order_C, hQ, w132073]
      ring
    rw [w242354, w306959.w136701 (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order
      (by omega)) hB0 (by rw [w020163]; omega), w020163]
  have w359991 : ∀ f ∈ R, (jp f).order = 0 ∨ (jp f).order ≤ -((g : ℤ) + 1) := by
    intro f hf
    obtain ⟨hI, hV⟩ := (w130204 f).1 hf
    obtain ⟨p, q, rfl⟩ := ((hrep f).2).1 hI
    by_cases hq : q = 0
    · left
      subst hq
      rw [w242354, w277108] at *
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hV ⊢
      refine le_antisymm ?_ hV
      by_cases hp : p = 0
      · simp [hp]
      · rw [(w306959.w330794 hp).2]
        omega
    · right
      rw [w974109 p q hq hV]
      omega
  have hu : ∀ i : ℕ, ∃ u ∈ R, (jp u).order = -((i : ℤ) + g + 1) ∧ u ≠ 0 ∧
      ∀ n ≤ 0, (w874362 u).coeff n = 0 := by
    intro i
    have w598021 : (X ^ i : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    obtain ⟨w307765, hQ⟩ := w306959.w330794 w598021
    have hs : ∀ n < -((i + g + 1 : ℕ) : ℤ), (aeval T (X ^ i : k[X]) * w874362 y).coeff n = 0 := by
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul w307765 w732630, hQ, natDegree_X_pow, w132073]
      push_cast at hn
      omega
    obtain ⟨P, hP⟩ := w306959.w921459 _ _ hs
    have w353112 : w874362 (aeval x (-P) + aeval x (X ^ i : k[X]) * y) =
        aeval T (X ^ i : k[X]) * w874362 y - aeval T P := by
      rw [w277108, map_neg]
      ring
    have w639332 : ∀ n ≤ 0, (w874362 (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).coeff n = 0 := by
      rw [w353112]
      exact hP
    have hV : 0 ≤ (w874362 (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).order := by
      rcases w306959.w930709 w639332 with h | h
      · rw [h, HahnSeries.order_zero]
      · omega
    have ho := w974109 (-P) (X ^ i) w598021 hV
    rw [natDegree_X_pow] at ho
    refine ⟨_, (w130204 _).2 ⟨(hrep _).2.2 ⟨-P, X ^ i, rfl⟩, hV⟩, ho, ?_, w639332⟩
    intro h0
    rw [h0, map_zero, HahnSeries.order_zero] at ho
    omega
  obtain ⟨u, w020529, -, hu0, w731504⟩ := hu 0
  have w866748 : w874362 u ≠ 0 := fun h => hu0 (w980286 (h.trans (map_zero w874362).symm))
  have hu1 : 1 ≤ (w874362 u).order := (w306959.w930709 w731504).resolve_left w866748
  have w489992 : ∀ z : K, IsIntegral S z → ∃ N : ℕ, u ^ N * z ∈ R := by
    intro z hz
    refine ⟨(-(w874362 z).order).toNat, (w130204 _).2 ⟨(((w130204 u).1 w020529).1.pow _).mul hz, ?_⟩⟩
    by_cases w333658 : z = 0
    · simp [w333658]
    have w261566 : w874362 z ≠ 0 := fun h => w333658 (w980286 (h.trans (map_zero w874362).symm))
    rw [map_mul, map_pow, HahnSeries.order_mul (pow_ne_zero _ w866748) w261566, HahnSeries.order_pow,
      nsmul_eq_mul]
    have hN := Int.self_le_toNat (-(w874362 z).order)
    nlinarith
  have w762077 : ∀ f : K, ∃ c ∈ R, c ≠ 0 ∧ c * f ∈ R := by
    intro f
    obtain ⟨p, q, s, hs0, w596599⟩ := (hrep f).1
    have w939158 : IsIntegral S (aeval x s) := (hrep _).2.2 ⟨s, 0, by simp⟩
    have hfI : IsIntegral S (f * aeval x s) := (hrep _).2.2 ⟨p, q, w596599⟩
    obtain ⟨w966260, h1⟩ := w489992 _ w939158
    obtain ⟨N2, h2'⟩ := w489992 _ hfI
    have w936455 : aeval x s ≠ 0 := fun h => hH.1 ⟨s, hs0, h⟩
    refine ⟨u ^ (w966260 + N2) * aeval x s, ?_, ?_, ?_⟩
    · have : u ^ (w966260 + N2) * aeval x s = u ^ N2 * (u ^ w966260 * aeval x s) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem w020529 _) h1
    · exact mul_ne_zero (pow_ne_zero _ hu0) w936455
    · have : u ^ (w966260 + N2) * aeval x s * f = u ^ w966260 * (u ^ N2 * (f * aeval x s)) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem w020529 _) h2'
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨c, hc, hc0, hcz⟩ := w762077 z
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc⟩, ?_⟩
    change z = c * z / c
    field_simp
  have w863065 : IsIntegrallyClosed R := by
    rw [isIntegrallyClosed_iff K]
    intro z hz
    have hzV : IsIntegral V z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom V
        fun r => ((w130204 r.1).1 r.2).2) (RingHom.id K) (by ext; rfl) hz
    have hzI : IsIntegral IC z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom IC
        fun r => ((w130204 r.1).1 r.2).1) (RingHom.id K) (by ext; rfl) hz
    have w055033 : IsIntegral S z := isIntegral_trans (A := IC) z hzI
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed V) hzV
    have w149360 : 0 ≤ (w874362 z).order := by
      rw [← hw]
      exact w.2
    exact ⟨⟨z, (w130204 z).2 ⟨w055033, w149360⟩⟩, rfl⟩
  let A : Subalgebra k k⸨X⸩ := R.map jp
  have hA : ∀ f ∈ A, f.order = 0 ∨ f.order ≤ -((g : ℤ) + 1) := by
    rintro f ⟨r, hr, rfl⟩
    exact w359991 r hr
  refine (E.w199792 k K g jp A ⟨fun f hf => ?_, ?_⟩
    (IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R jp w289021).toRingEquiv)
    ⟨?_, fun f => ?_⟩).1
  · rcases hA f hf with h | h <;> omega
  · have w181343 : {n : ℕ | ∀ f ∈ A, f.order ≠ -n} = (Finset.Icc 1 g : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro h
        constructor
        · by_contra h0
          have hn : n = 0 := by omega
          apply h 1 A.one_mem
          simp [hn]
        · by_contra hn
          obtain ⟨v, w910205, hvo, -⟩ := hu (n - (g + 1))
          apply h (jp v) ⟨v, w910205, rfl⟩
          rw [hvo]
          omega
      · rintro ⟨h1, h2⟩ f hf
        rcases hA f hf with h | h <;> omega
    rw [w181343, Set.encard_coe_eq_coe_finsetCard]
    simp
  · rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := w762077 f
    refine ⟨jp c, ⟨c, hc, rfl⟩, fun h => hc0 (w289021 (h.trans (map_zero jp).symm)), ?_⟩
    rw [← map_mul]
    exact ⟨c * f, hcf, rfl⟩

end w439130.w705092.w113691
