import P.M40050

namespace w439130.w902588.v581810

open IntermediateField Polynomial
open scoped NNReal Classical

namespace w549237

section w569116
variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem v767216 (w473844 : w325526) (P : w877358 k F) : P.val 0 = 0 := by
  unfold w877358.val
  split_ifs with h
  · have hs := Classical.choose_spec h
    by_contra w713276
    rcases hs with hs | hs
    · rw [zero_sub, neg_eq_zero] at hs
      exact w713276 ((algebraMap k F).injective (hs.trans (map_zero _).symm))
    · rw [zero_sub, ← map_neg] at hs
      have h2 := w473844.w041664 k F P _ (neg_ne_zero.mpr w713276)
      omega
  · rfl

theorem w422358 (w473844 : w325526) (P : w877358 k F) (z : F) : ∀ n, P.v706487 z 0 n = 0
  | 0 => by simp [w877358.v706487]
  | n + 1 => by simp [w877358.v706487, w422358 w473844 P z n, v767216 w473844 P]

theorem w235626 (w473844 : w325526) (P : w877358 k F) (z : F) (i : ℤ) : P.v010477 z i 0 = 0 := by
  unfold w877358.v010477
  split_ifs
  · rfl
  · rw [w422358 w473844 P z, v767216 w473844 P]

theorem w245129 (w473844 : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) {f : F} {n : ℤ}
    (hf : P.v494659 n f) {i : ℤ} (hi : i < n) : P.v010477 z i f = 0 := by
  by_cases h0 : f = 0
  · subst h0; exact w235626 w473844 P z i
  · rcases hf with h | h
    · exact absurd h h0
    · exact (w473844.w604795 k F P z f hz h0).1 i (by omega)

theorem w041900 (w473844 : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) {f : F} {n : ℤ}
    (h : ∀ i < n, P.v010477 z i f = 0) : P.v494659 n f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    by_contra hlt
    push_neg at hlt
    exact (w473844.w604795 k F P z f hz h0).2 (h _ hlt)

theorem v018103 (w473844 : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (f : F) (i : ℤ) :
    (P.v891008 z f).coeff i = P.v010477 z i f := by
  have w628890 : (Function.support fun i => P.v010477 z i f).IsPWO := by
    by_cases h0 : f = 0
    · subst h0; simp [w235626 w473844 P z]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.v121985 f, fun i hi => ?_⟩)
      by_contra h
      exact hi ((w473844.w604795 k F P z f hz h0).1 i (not_le.mp h))
  unfold w877358.v891008
  rw [dif_pos w628890]

theorem w517844 (w473844 : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (f g : F) (c : k)
    (i : ℤ) : P.v010477 z i (f - algebraMap k F c * g) = P.v010477 z i f - c * P.v010477 z i g := by
  obtain ⟨φ, hφ, -⟩ := w473844.w695463 k F P z hz
  have hs : ∀ x : LaurentSeries k, (algebraMap k (LaurentSeries k) c * x).coeff i = c * x.coeff i := fun x => by
    simp [HahnSeries.algebraMap_apply']
  rw [← v018103 w473844 P hz, ← hφ, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, hs, hφ, hφ,
    v018103 w473844 P hz, v018103 w473844 P hz]

end w569116

theorem w442727 {Ω : Type} [Field Ω] (d : Derivation ℤ Ω Ω) (x : Ω) : d x⁻¹ = -(x⁻¹ ^ 2 * d x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

def v625225 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω) (d : Derivation ℤ Ω Ω)
    (h : ∀ x ∈ N, d x ∈ N) : Derivation ℤ N N :=
  Derivation.mk'
    { toFun := fun x => ⟨d x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun n x => Subtype.ext (by simp) }
    fun x y => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

theorem w796451 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω)
    (d : Derivation ℤ Ω Ω) (h : ∀ x ∈ N, d x ∈ N) (x : N) : (v625225 N d h x : Ω) = d x := rfl

noncomputable def w893319 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') : Derivation ℤ L L :=
  Derivation.mk'
    { toFun := fun c => Classical.choose (h c)
      map_add' := fun x y => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have e2 := (Classical.choose_spec (h y)).symm
        have w694113 := (Classical.choose_spec (h (x + y))).symm
        rw [w694113]; simp only [e1, e2, map_add])
      map_smul' := fun n x => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have w694113 := (Classical.choose_spec (h (n • x))).symm
        rw [w694113]; simp only [RingHom.id_apply, e1, map_zsmul]) }
    fun x y => (algebraMap L Ω).injective (by
      have e1 := (Classical.choose_spec (h x)).symm
      have e2 := (Classical.choose_spec (h y)).symm
      have w694113 := (Classical.choose_spec (h (x * y))).symm
      show algebraMap L Ω (Classical.choose (h (x * y))) =
        algebraMap L Ω (x • Classical.choose (h y) + y • Classical.choose (h x))
      rw [w694113]; simp only [e1, e2, map_add, map_mul, smul_eq_mul, Derivation.leibniz])

theorem w103181 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') (c : L) :
    algebraMap L Ω (w893319 d h c) = d (algebraMap L Ω c) := (Classical.choose_spec (h c)).symm

theorem w050415 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : v696127 L t)
    (d : Derivation ℤ Ω Ω) (w718289 : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c')
    (N : IntermediateField L⟮t⟯ Ω) (ht : d t ∈ N) : ∀ x ∈ N, d x ∈ N := by
  haveI := hB.char
  have hsub : ∀ y : Ω, y ∈ L⟮t⟯ → y ∈ N := fun y hy => N.algebraMap_mem ⟨y, hy⟩
  let T : Subfield Ω :=
    { carrier := {x | x ∈ N ∧ d x ∈ N}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      one_mem' := ⟨one_mem N, by rw [Derivation.map_one_eq_zero]; exact zero_mem N⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem N, by rw [map_zero]; exact zero_mem N⟩
      neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
      inv_mem' := fun x hx => ⟨inv_mem hx.1, by
        rw [w442727 d x]
        exact neg_mem (mul_mem (pow_mem (inv_mem hx.1) 2) hx.2)⟩ }
  have w420806 : ∀ c : L, algebraMap L Ω c ∈ T := fun c => by
    obtain ⟨c', hc'⟩ := w718289 c
    exact ⟨hsub _ (IntermediateField.algebraMap_mem _ c), by
      rw [hc']; exact hsub _ (IntermediateField.algebraMap_mem _ c')⟩
  have hle : L⟮t⟯ ≤ T.toIntermediateField w420806 :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨hsub _ (IntermediateField.mem_adjoin_simple_self L t), ht⟩
  have h1 : ∀ y ∈ L⟮t⟯, d y ∈ N := fun y hy => (hle hy).2
  intro x hx
  have key : ∀ p : (L⟮t⟯)[X], d (aeval x p) - aeval x (derivative p) * d x ∈ N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : d (aeval x (p + q)) - aeval x (derivative (p + q)) * d x =
          (d (aeval x p) - aeval x (derivative p) * d x) + (d (aeval x q) - aeval x (derivative q) * d x) := by
        simp only [map_add, Polynomial.derivative_add]; ring
      rw [e]; exact add_mem hp hq
    | monomial n a =>
      have e : d (aeval x (monomial n a)) - aeval x (derivative (monomial n a)) * d x =
          x ^ n * d (algebraMap L⟮t⟯ Ω a) := by
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
          Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
        ring
      rw [e]; exact mul_mem (pow_mem hx n) (h1 _ a.2)
  have halg : IsIntegral L⟮t⟯ x := (hB.alg.isAlgebraic x).isIntegral
  haveI : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have hsep : (minpoly L⟮t⟯ x).Separable := (minpoly.irreducible halg).separable
  have h0 := key (minpoly L⟮t⟯ x)
  rw [minpoly.aeval, map_zero, zero_sub] at h0
  have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have hmem : aeval x (derivative (minpoly L⟮t⟯ x)) ∈ N := by
    have := Polynomial.aeval_algebraMap_apply Ω (⟨x, hx⟩ : N) (derivative (minpoly L⟮t⟯ x))
    rw [show algebraMap N Ω ⟨x, hx⟩ = x from rfl] at this
    rw [this]; exact SetLike.coe_mem _
  have := mul_mem (inv_mem hmem) (neg_mem h0)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ w713276, one_mul] at this

end w549237

set_option maxHeartbeats 2000000 in
open w549237 in
theorem w075488 : w610019 := by
  intro w473844 w245618 L Ω _ _ _ t hB b d u w718289 hu0 hu1 hdu
  have w878357 := w245618.mean L Ω t hB
  haveI := hB.char
  have core : ∀ c : Ω, b.1 (d c) ≤ b.1 c ∧ ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → c ≠ 0 →
      ∃ ρ : ℚ, w553964 (b.1 c) = ρ * w553964 (b.1 u) ∧ b.1 (d c / c - ρ) < 1) := by
    intro c
    obtain ⟨N, -, hs, -⟩ := w878357.level ⟨⊥, inferInstance⟩ {d t, u, c}
    have hdt : d t ∈ N.1 := hs _ (by simp)
    have hu : u ∈ N.1 := hs _ (by simp)
    have hc : c ∈ N.1 := hs _ (by simp)
    have hst := w050415 hB d w718289 N.1 hdt
    obtain ⟨w459568, π, -, -, hlg, -⟩ := w878357.w683356 N
    obtain ⟨hunit, -, -⟩ := w878357.w405995 N b
    letI := w459568
    set P := π b with hP
    obtain ⟨z, hz⟩ := w473844.w477299 L N.1 P
    set a := v625225 N.1 d hst with ha
    set bL := w893319 d w718289 with hbL
    have hcomp : ∀ c : L, a (algebraMap L N.1 c) = algebraMap L N.1 (bL c) := fun c =>
      Subtype.ext ((w103181 d w718289 c).symm)
    obtain ⟨-, w365541⟩ := w473844.w078483 L N.1 P z a bL hz hcomp
    have w488868 : ∀ y : N.1, y ≠ 0 → (b.1 (y : Ω) : ℝ) = Real.exp (-(P.v121985 y * b.v791575 N)) := by
      intro y hy
      have hpos : (0 : ℝ) < b.1 (y : Ω) := by
        have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
        exact_mod_cast pos_iff_ne_zero.mpr this
      have h := hlg b y
      unfold w553964 at h
      rw [← Real.exp_log hpos]
      congr 1
      linarith
    have w762989 : ∀ y y' : N.1, y' ≠ 0 → P.v494659 (P.v121985 y') y → b.1 (y : Ω) ≤ b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]; simp
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_le_coe, w488868 y hy, w488868 y' hy', Real.exp_le_exp]
          have : (P.v121985 y' : ℝ) ≤ P.v121985 y := by exact_mod_cast h
          nlinarith
    have w377607 : ∀ y y' : N.1, y' ≠ 0 → P.v494659 (P.v121985 y' + 1) y → b.1 (y : Ω) < b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]
        have : b.1 (y' : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy' (Subtype.ext h))
        simpa using pos_iff_ne_zero.mpr this
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_lt_coe, w488868 y hy, w488868 y' hy', Real.exp_lt_exp]
          have : (P.v121985 y' : ℝ) + 1 ≤ P.v121985 y := by exact_mod_cast h
          nlinarith
    have w512953 : ∀ y y' : N.1, y' ≠ 0 → b.1 (y : Ω) ≤ b.1 (y' : Ω) → P.v494659 (P.v121985 y') y := by
      intro y y' hy' h
      by_cases hy : y = 0
      · exact Or.inl hy
      · right
        rw [← NNReal.coe_le_coe, w488868 y hy, w488868 y' hy', Real.exp_le_exp] at h
        have : (P.v121985 y' : ℝ) ≤ P.v121985 y := by nlinarith
        exact_mod_cast this
    set w820613 : N.1 := ⟨u, hu⟩ with w506213
    have w185943 : w820613 ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
    set e := P.v121985 w820613 with he
    have he1 : 1 ≤ e := by
      have h := NNReal.coe_lt_coe.mpr hu1
      rw [show (u : Ω) = (w820613 : Ω) from rfl, w488868 w820613 w185943, NNReal.coe_one, ← Real.exp_zero, Real.exp_lt_exp] at h
      by_contra hh
      have : (e : ℝ) ≤ 0 := by exact_mod_cast (by omega : e ≤ 0)
      nlinarith
    have hau : P.v494659 e (a w820613) := w512953 (a w820613) w820613 w185943 hdu
    have w288849 : P.v494659 e w820613 := Or.inr le_rfl
    have hce : P.v010477 z e w820613 ≠ 0 := (w473844.w604795 L N.1 P z w820613 hz w185943).2
    have w842380 : (e : L) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have w922698 : P.v494659 1 (a z) := by
      by_contra hcon
      have w858910 : a z ≠ 0 := fun h => hcon (Or.inl h)
      have hm : P.v121985 (a z) ≤ 0 := by
        by_contra h'; exact hcon (Or.inr (by omega))
      set m := P.v121985 (a z) with hm'
      have h := w365541 w820613 (e + m - 1)
      rw [show e + m - 1 + 1 - P.v121985 w820613 = m by omega, Finset.Icc_self, Finset.sum_singleton,
        show e + m - 1 - m + 1 = e by ring, w245129 w473844 P hz hau (by omega : e + m - 1 < e),
        w245129 w473844 P hz w288849 (by omega : e + m - 1 < e), map_zero, zero_add] at h
      have w672386 : P.v010477 z m (a z) ≠ 0 := (w473844.w604795 L N.1 P z (a z) hz w858910).2
      exact mul_ne_zero (mul_ne_zero w672386 w842380) hce h.symm
    have w592627 : ∀ y : N.1, y ≠ 0 → P.v494659 (P.v121985 y) (a y) := by
      intro y hy
      by_contra hcon
      have w200427 : a y ≠ 0 := fun h => hcon (Or.inl h)
      have hlt : P.v121985 (a y) < P.v121985 y := by
        by_contra h'; exact hcon (Or.inr (by omega))
      have h := (w473844.w604795 L N.1 P z (a y) hz w200427).2
      apply h
      rw [w365541 y, w245129 w473844 P hz (Or.inr le_rfl : P.v494659 (P.v121985 y) y) hlt, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases w852336 : a z = 0
      · rw [w852336, w235626 w473844 P z, zero_mul, zero_mul]
      · rcases w922698 with h1 | h1
        · exact absurd h1 w852336
        · rw [Finset.mem_Icc] at hj; omega
    refine ⟨?_, fun h0 h1 hc0 => ?_⟩
    · by_cases hc0 : c = 0
      · simp [hc0]
      · have hy : (⟨c, hc⟩ : N.1) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
        exact w762989 (a ⟨c, hc⟩) ⟨c, hc⟩ hy (w592627 _ hy)
    · have w627104 : ∀ x, bL x = 0 := fun x => (algebraMap L Ω).injective (by
        rw [map_zero, hbL, w103181, h0])
      have haU : a w820613 = w820613 := Subtype.ext h1
      have w858910 : a z ≠ 0 := by
        intro w333658
        have h := w365541 w820613 e
        rw [haU, w627104, zero_add, Finset.sum_eq_zero (fun j _ => by rw [w333658, w235626 w473844 P z, zero_mul, zero_mul])]
          at h
        exact hce h
      have hm1 : P.v121985 (a z) = 1 := by
        rcases w922698 with h | h
        · exact absurd h w858910
        · by_contra w713276
          have h2 := w365541 w820613 e
          rw [haU, w627104, zero_add, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h2
          exact hce h2
      have hγ : P.v010477 z 1 (a z) * (e : L) = 1 := by
        have h2 := w365541 w820613 e
        rw [haU, w627104, zero_add, hm1, show e + 1 - P.v121985 w820613 = 1 by omega, Finset.Icc_self, Finset.sum_singleton,
          show e - 1 + 1 = e by ring] at h2
        have : P.v010477 z e w820613 * (P.v010477 z 1 (a z) * (e : L)) = P.v010477 z e w820613 * 1 := by
          rw [mul_one]; nth_rewrite 2 [h2]; ring
        exact mul_left_cancel₀ hce this
      set y : N.1 := ⟨c, hc⟩ with hy'
      have hy : y ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      set r := P.v121985 y with hr
      refine ⟨(r : ℚ) / e, ?_, ?_⟩
      · rw [show (c : Ω) = (y : Ω) from rfl, show (u : Ω) = (w820613 : Ω) from rfl, hlg b y, hlg b w820613]
        have : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
        field_simp
        try ring
      · set ρ : ℚ := (r : ℚ) / e with hρ
        set g : N.1 := a y - algebraMap L N.1 (ρ : L) * y with hg
        have w586594 : (ρ : L) = (r : L) / (e : L) := by rw [hρ]; push_cast; ring
        have hcg : ∀ i < r + 1, P.v010477 z i g = 0 := by
          intro i hi
          rw [hg, w517844 w473844 P hz]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hi | hi
          · rw [w245129 w473844 P hz (w592627 y hy) hi, w245129 w473844 P hz (Or.inr le_rfl : P.v494659 r y) hi, mul_zero,
              sub_zero]
          · subst hi
            rw [w365541 y, w627104, zero_add, hm1, show P.v121985 y + 1 - P.v121985 y = 1 by ring, Finset.Icc_self,
              Finset.sum_singleton, show P.v121985 y - 1 + 1 = P.v121985 y by ring, w586594,
              eq_inv_of_mul_eq_one_left hγ]
            field_simp
            ring
        have hgb : b.1 (g : Ω) < b.1 (y : Ω) := w377607 g y hy (w041900 w473844 P hz hcg)
        have w783857 : (g : Ω) = d c - (ρ : Ω) * c := by
          rw [hg, ← map_ratCast (algebraMap L Ω)]
          rfl
        have : d c / c - (ρ : Ω) = (d c - (ρ : Ω) * c) / c := by field_simp
        rw [this, map_div₀, ← w783857]
        have hpos : 0 < b.1 (y : Ω) := by
          have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
          exact pos_iff_ne_zero.mpr this
        exact (div_lt_one hpos).mpr hgb
  exact ⟨fun c => (core c).1, fun h0 h1 c hc => (core c).2 h0 h1 hc⟩

end w439130.w902588.v581810
