import Mathlib
import P.M45174
import P.M94408
import P.M59705
import P.M96382

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.V.w953727

noncomputable section

section w851393

variable {K : Type} [Field K] [NumberField K]

theorem w308349 (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem w277769 (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := w308349 w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem w616988 (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end w851393

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def w217705 : (w651222 l).toAffine.Point →+ (w651222 (ι l)).toAffine.Point :=
  (w733392.C.w082847 (AlgebraicClosure K) ℂ ι l).choose

theorem w681880 : Function.Injective (w217705 ι l) :=
  (w733392.C.w082847 (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem w541796 (x y : AlgebraicClosure K) (h : (w651222 l).toAffine.Nonsingular x y) :
    ∃ h' : (w651222 (ι l)).toAffine.Nonsingular (ι x) (ι y), w217705 ι l (.some x y h) = .some _ _ h' :=
  (w733392.C.w082847 (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem w064723 (x y : AlgebraicClosure K) :
    (w651222 (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (w651222 l).toAffine.Nonsingular x y := by
  have hW : (w651222 l).toAffine.map ι = (w651222 (ι l)).toAffine := by
    ext <;> simp [w651222, v150566]
  rw [← hW]
  exact (w651222 l).toAffine.map_nonsingular ι.injective x y

theorem w614538 (x y : ℂ) (h : (w651222 (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (w217705 ι l).range := by
  obtain ⟨a, rfl⟩ := w616988 ι x hx
  obtain ⟨b, rfl⟩ := w616988 ι y hy
  have hab := (w064723 ι l a b).mp h
  obtain ⟨h', e⟩ := w541796 ι l a b hab
  exact ⟨_, e⟩

theorem w515746 (R : (w651222 (ι l)).toAffine.Point) (hR : R ∈ (w217705 ι l).range) :
    IsAlgebraic ℚ (w972207 R) ∧ IsAlgebraic ℚ (w733392.V.w281531 R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (w972207 (w217705 ι l 0)) ∧ IsAlgebraic ℚ (w733392.V.w281531 (w217705 ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := w541796 ι l x y h
    rw [e]; exact ⟨w277769 ι x, w277769 ι y⟩

theorem w387177 (T : (w651222 (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (w217705 ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := w733392.w556726.w755078 (ι l) (w277769 ι l) x y h hT
    exact w614538 ι l x y h hx hy

theorem w041239 (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section w472418

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : w069397 L (v150566 (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem w536238 (hβ : β ≠ 0) (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (w651222 (ι l)).toAffine.Point) (hT : T ∈ w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l))) :
    T ∈ (w217705 ι l).range := by
  obtain ⟨w081924, w441061, -⟩ := w317708 (ι l) L hf
  have := w357805 (ι l) L (w281588 L β hβ) w081924 w441061 (w301199 L β hβ w859765)
  apply w387177 ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l))))
  have hk := h1.addOrderOf_pos
  have w532320 := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l)))) • T = 0 := by
    have := congrArg Subtype.val w532320; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem w809034 (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← w041239]
  exact ((w037934 L β w859765).tower_top (A := ℚ)).isAlgebraic

theorem w060688 (hβ : β ≠ 0) (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (w651222 l).toAffine.Point) :
    v054334 (ι l) L hf β w859765 (w217705 ι l Q) ∈ (w217705 ι l).range := by
  obtain ⟨w081924, w441061, hsurj⟩ := w317708 (ι l) L hf
  set L' := w281588 L β hβ with hL'
  have w257914 := w301199 L β hβ w859765
  have := w357805 (ι l) L L' w081924 w441061 w257914
  have hA : ∀ R ∈ (w217705 ι l).range, w972207 R ∈ algebraicClosure ℚ ℂ ∧
      w733392.V.w281531 R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := w515746 ι l R hR
    exact ⟨(w041239 _).mp a, (w041239 _).mp b⟩
  have w050874 := w536238 ι l L hf β hβ w859765
  have w393177 := w809034 L β w859765
  have w970366 : v150566 (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [v150566]; exact neg_mem (add_mem (one_mem _) ((w041239 _).mp (w277769 ι l)))
  have hP : w217705 ι l Q ∈ (w217705 ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (w217705 ι l Q)
  rw [← hz, w328829]
  by_cases w799983 : z ∈ L'.lattice
  · rw [(w441061 _).mpr ((w055250 L β hβ z).mp w799983)]; exact ⟨0, map_zero _⟩
  have w811480 : z ∉ L.lattice := fun h => w799983 (w257914 h)
  have w419629 : β * z ∉ L.lattice := fun h => w799983 ((w055250 L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := w033038 (ι l) L w441061 (β * z) w419629
  rw [e2]
  rw [← hz] at hP
  have w790002 : ∀ T ∈ w711415 L L' (v150566 (ι l)) (w651222 (ι l)),
      w582343 L (v150566 (ι l)) (w651222 (ι l)) z + T ∈ (w217705 ι l).range :=
    fun T hT => add_mem hP (w050874 T hT)
  apply w614538
  · rw [w041239]
    have e := w574877 (ι l) L L' w081924 w441061 w257914 z w799983
    have ex : w229205 L (v150566 (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - v150566 (ι l) / 3) +
        β⁻¹ ^ 2 * (v150566 (ι l) / 3) - v150566 (ι l) / 3 := by
      simp only [w229205]; rw [w662064 L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem w393177) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (w790002 T ?_)).1 (hA _ (w050874 T ?_)).1)))
      (mul_mem (pow_mem (inv_mem w393177) 2) (div_mem w970366 h3))) (div_mem w970366 h3)
    · rw [w936675] at hT; exact hT.1
    · rw [w936675] at hT; exact hT.1
  · rw [w041239]
    have e := w273346 (ι l) L L' w081924 w441061 w257914 z w799983
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have w445233 : w904413 L (β * z) = β⁻¹ ^ 3 * w904413 L' z := by
      simp only [w904413]; rw [w321080 L β hβ z, ← hL']; ring
    rw [w445233, e]
    refine mul_mem (pow_mem (inv_mem w393177) 3) (sum_mem fun T hT => (hA _ (w790002 T ?_)).2)
    simpa using hT

def w632225 (hβ : β ≠ 0) (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (w651222 l).toAffine.Point →+ (w651222 l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (w060688 ι l L hf β hβ w859765 Q).choose) (by
    intro P Q
    apply w681880 ι l
    have h1 := (w060688 ι l L hf β hβ w859765 (P + Q)).choose_spec
    have h2 := (w060688 ι l L hf β hβ w859765 P).choose_spec
    have h3 := (w060688 ι l L hf β hβ w859765 Q).choose_spec
    calc _ = v054334 (ι l) L hf β w859765 (w217705 ι l (P + Q)) := h1
      _ = v054334 (ι l) L hf β w859765 (w217705 ι l P) + v054334 (ι l) L hf β w859765 (w217705 ι l Q) := by
          rw [map_add, map_add]
      _ = w217705 ι l (w060688 ι l L hf β hβ w859765 P).choose +
          w217705 ι l (w060688 ι l L hf β hβ w859765 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem w175176 (hβ : β ≠ 0) (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (w651222 l).toAffine.Point) :
    w217705 ι l (w632225 ι l L hf β hβ w859765 Q) = v054334 (ι l) L hf β w859765 (w217705 ι l Q) :=
  (w060688 ι l L hf β hβ w859765 Q).choose_spec

end w472418

section w893690

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem w190951 (T : (w651222 l).toAffine.Point) : w972207 (w217705 ι l T) = ι (w972207 T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show w972207 (w217705 ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := w541796 ι l x y h
    rw [e]; rfl

theorem w770776 (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [w466378, w466378]; simp

theorem w307459 (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [w690934, w690934]; simp [map_ofNat]

end w893690

section w978037

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : w069397 L (v150566 (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def v591158 : AddSubgroup (w651222 l).toAffine.Point :=
  (w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l))).comap (w217705 ι l)

include hf w859765 in
theorem w881649 : Finite (v591158 ι l L β hβ) := by
  obtain ⟨w081924, w441061, -⟩ := w317708 (ι l) L hf
  have := w357805 (ι l) L (w281588 L β hβ) w081924 w441061 (w301199 L β hβ w859765)
  exact Finite.of_injective (fun T : v591158 ι l L β hβ =>
    (⟨w217705 ι l T, T.2⟩ : w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l))))
    (fun a b h => Subtype.ext (w681880 ι l (congrArg Subtype.val h)))

def w327352 : AlgebraicClosure K := (w616988 ι β ((w041239 β).mpr (w809034 L β w859765))).choose

theorem w360887 : ι (w327352 ι L β w859765) = β :=
  (w616988 ι β ((w041239 β).mpr (w809034 L β w859765))).choose_spec

def w771037 [Finite (v591158 ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((w327352 ι L β w859765)⁻¹ ^ 2) *
    (w733392.V.w248530 l (v591158 ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (v150566 l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (v150566 l / 3)

def w516666 [Finite (v591158 ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (w713356 l (v591158 ι l L β hβ)).toFinset, (X - C (w972207 T))

theorem w827494 [Finite (v591158 ι l L β hβ)]
    [Finite (w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l)))]
    (w050874 : ∀ T ∈ w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l)), T ∈ (w217705 ι l).range)
    (g : (w651222 (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (w713356 (ι l) (w711415 L (w281588 L β hβ) (v150566 (ι l)) (w651222 (ι l)))).toFinset, g T =
      ∑ T ∈ (w713356 l (v591158 ι l L β hβ)).toFinset, g (w217705 ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => w217705 ι l T)
  · intro T hT
    rw [w936675] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (w681880 ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact w681880 ι l h
  · intro T hT
    rw [w936675] at hT
    obtain ⟨T', rfl⟩ := w050874 T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [w936675]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem w945269 [Finite (v591158 ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (w651222 l).toAffine.Nonsingular x y)
    (hb : ((w771037 ι l L β hβ w859765).denom * w516666 ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (w651222 l).toAffine.Nonsingular
      (((w771037 ι l L β hβ w859765).num * w516666 ι l L β hβ).eval x /
        ((w771037 ι l L β hβ w859765).denom * w516666 ι l L β hβ).eval x) y'),
      w632225 ι l L hf β hβ w859765 (.some x y h) = .some _ _ h' := by
  obtain ⟨w081924, w441061, hsurj⟩ := w317708 (ι l) L hf
  set L' := w281588 L β hβ with hL'
  have w257914 := w301199 L β hβ w859765
  have := w357805 (ι l) L L' w081924 w441061 w257914
  set w217210 := w711415 L L' (v150566 (ι l)) (w651222 (ι l)) with w376090
  have w050874 := w536238 ι l L hf β hβ w859765
  rw [eval_mul] at hb
  obtain ⟨hdx, w252782⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := w541796 ι l x y h
  obtain ⟨z, hz⟩ := hsurj (w217705 ι l (.some x y h))
  have w811480 : z ∉ L.lattice := by
    intro hm
    rw [(w441061 z).mpr hm, e1] at hz
    cases hz
  obtain ⟨w860464, w791086⟩ := w033038 (ι l) L w441061 z w811480
  have hxz : w229205 L (v150566 (ι l)) z = ι x := by
    have := hz; rw [e1, w791086] at this; simp only [Point.some.injEq] at this; exact this.1
  have w799983 : z ∉ L'.lattice := by
    intro hm
    apply w252782
    rw [w516666, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [w936675]
      refine ⟨?_, fun h0 => by cases h0⟩
      show w217705 ι l (.some x y h) ∈ w217210
      rw [← hz]; exact (w226711 (ι l) L L' w081924 _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have w419629 : β * z ∉ L.lattice := fun hm => w799983 ((w055250 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := w033038 (ι l) L w441061 (β * z) w419629
  have hspec := w175176 ι l L hf β hβ w859765 (.some x y h)
  rw [← hz, w328829, e2] at hspec
  have w036682 : ∀ T ∈ (w713356 l (v591158 ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (w972207 T) ≠ 0 := by
    rw [w516666, eval_prod, Finset.prod_ne_zero_iff] at w252782
    intro T hT
    have := w252782 T hT
    simpa using this
  have w560011 := w459776 l (v591158 ι l L β hβ) x w036682
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at w560011
  have w389342 := w560011.v944032.1
  obtain ⟨p, q, hq, w221785, w573381, -⟩ := w560011
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  set w304611 := w327352 ι L β w859765 with w413635
  have w574969 : w771037 ι l L β hβ w859765 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (w304611⁻¹ ^ 2) * (p + C (v150566 l / 3) * q) - C (v150566 l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [w771037, w221785]
    have := w931142 w190203
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have w642067 := w958458 (RingHom.id (AlgebraicClosure K)) x
    (C (w304611⁻¹ ^ 2) * (p + C (v150566 l / 3) * q) - C (v150566 l / 3) * q) q hq
  rw [← w574969] at w642067
  have hab : ((w771037 ι l L β hβ w859765).num * w516666 ι l L β hβ).eval x /
      ((w771037 ι l L β hβ w859765).denom * w516666 ι l L β hβ).eval x = w304611⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (w733392.V.w248530 l (v591158 ι l L β hβ)) + v150566 l / 3) - v150566 l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ w252782]
    have w694113 : RatFunc.eval (RingHom.id _) x (w771037 ι l L β hβ w859765) =
        (w771037 ι l L β hβ w859765).num.eval x / (w771037 ι l L β hβ w859765).denom.eval x := rfl
    rw [← w694113, w642067, w389342, w573381]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ w217210, w582343 L (v150566 (ι l)) (w651222 (ι l)) z ≠ w733392.V.w910061 (ι l) ℂ T := by
    intro T hT he
    rw [w986343] at he
    obtain ⟨w, hw, rfl⟩ := (w226711 (ι l) L L' w081924 T).mp hT
    have := (w183808 (ι l) L w081924 w441061 z w).mp he
    exact w799983 (by have h3 := L'.lattice.add_mem (w257914 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, w284895⟩ := w355885 (ι l) w217210 (w582343 L (v150566 (ι l)) (w651222 (ι l)) z) hSC
  have w858429 := w459776 (ι l) w217210 (w972207 (w582343 L (v150566 (ι l)) (w651222 (ι l)) z)) (fun T hT => (w284895 T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at w858429
  have w887566 := w858429.v944032.1
  have ha := (w930639 (ι l) L L' hf w257914).2 z w799983
  rw [← (w201180 (ι l) L w441061 z w811480).1, w887566] at ha
  rw [(w201180 (ι l) L w441061 z w811480).1, hxz] at ha
  rw [w827494 ι l L β hβ w050874] at ha
  simp only [w190951, w307459, w770776] at ha
  have w332909 : w229205 L (v150566 (ι l)) (β * z) = ι (w304611⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (w733392.V.w248530 l (v591158 ι l L β hβ)) + v150566 l / 3) - v150566 l / 3) := by
    rw [w389342]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [w413635, w360887 ι L β w859765]
    have w033666 : ι (v150566 l) = v150566 (ι l) := by simp [v150566]
    rw [w033666]
    simp only [w229205]
    rw [w662064 L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - v150566 (ι l) / 3) + v150566 (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : w632225 ι l L hf β hβ w859765 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change w217705 ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := w541796 ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((w771037 ι l L β hβ w859765).num * w516666 ι l L β hβ).eval x /
        ((w771037 ι l L β hβ w859765).denom * w516666 ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, w332909, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem w691025 (w526626 : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, w632225 ι l L hf β hβ w859765 P ≠ n • P := by
  obtain ⟨w081924, w441061, hsurj⟩ := w317708 (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (w859765 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have w110892 : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact w526626 n (by linear_combination h)
    · exact w026040 L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have w188908 : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨w986238, w779527⟩ := w363986 L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply w110892
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have w796801 : p • w582343 L (v150566 (ι l)) (w651222 (ι l)) w = 0 := by
    have := map_nsmul (w447192 (ι l) L w081924) p w
    simp only [w447192, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (w441061 _).mpr L.ω₁_mem_lattice
  have w472461 : addOrderOf (w582343 L (v150566 (ι l)) (w651222 (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, w796801⟩).addOrderOf_pos.ne'
  obtain ⟨w642604, hPK⟩ := w387177 ι l _ w472461
  refine ⟨w642604, fun heq => w188908 ?_⟩
  have h2 := congrArg (w217705 ι l) heq
  rw [w175176, hPK, map_zsmul, hPK, w328829] at h2
  have h3 := map_zsmul (w447192 (ι l) L w081924) n w
  simp only [w447192, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, w183808 (ι l) L w081924 w441061] at h2
  rw [sub_mul]; exact h2

end w978037

section w446682

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem w669140 (l : AlgebraicClosure K)
    (w775528 : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (w553929 : w775528 • W.baseChange (AlgebraicClosure K) = w651222 l) (w308160 : l ≠ 0) (w239942 : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (w775528.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := w775528.u.ne_zero
  set r := w775528.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ w553929
  have w608183 := congrArg WeierstrassCurve.b₄ w553929
  have E6 := congrArg WeierstrassCurve.b₆ w553929
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at w608183
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have w265444 : (w651222 l).b₂ = 4 * v150566 l := by simp [WeierstrassCurve.b₂, w651222]
  have w530505 : (w651222 l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, w651222]
  have w891019 : (w651222 l).b₆ = 0 := by simp [WeierstrassCurve.b₆, w651222]
  rw [w265444] at E2
  rw [w530505] at w608183
  rw [w891019] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 w608183 E6
  rw [← hu, ← hr, ← hφ] at E2 w608183 E6
  have w347809 : φ W.b₂ = 4 * v150566 l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have w503436 : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at w608183; linear_combination w608183
  have w515378 : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [w515378, w503436, w347809]
    simp only [v150566]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have w432456 : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 w308160)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 w308160)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr w239942))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr w239942))
  refine ⟨⟨e, u, w432456, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem w182787 (fr : F.Frame W)
    (ψ : (w651222 fr.lam).toAffine.Point →+ (w651222 fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (w055743 : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (w651222 fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (w651222 fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : w203433 W := by
  obtain ⟨hns, w081924, hbij⟩ := w733392.C.w998465 K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.v749107 w081924) hbij with he
  have w167635 : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.v749107 (.some x y h) = _
    classical
    show (if h' : (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (w651222 fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.v407895 ≠ 0 := by
    rw [F.Frame.v407895]; exact w733392.C.w409227.w405141 fr
  set σ : (AlgebraicClosure K)[X] := C fr.v407895⁻¹ * (X - C (fr.e 0)) with hσ
  have w507174 : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.v407895 * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact w055743 h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, w507174] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have w004806 : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, w167635, hψ, hQ]
      rw [hφ]
      rcases w038899 : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [w038899] at w004806
        change e 0 = _ at w004806
        rw [map_zero] at w004806
        cases w004806
      · rw [w038899, w167635] at w004806
        simp only [Point.some.injEq] at w004806
        have hx0 : x₀ = (C fr.v407895 * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, w507174]
          have w966046 : x₀ = fr.v407895 * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [w966046, w004806.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end w446682

end

end w733392.w556726.w772494

namespace w733392.w556726

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.w556726.w772494

theorem w782606 : w733392.w556726.U.w284696 := by
  intro K _ _ W _ l w068746 ι L hf β w859765 w526626
  obtain ⟨w775528, w553929⟩ := w068746
  obtain ⟨w081924, w441061, -⟩ := w317708 (ι l) L hf
  obtain ⟨w308160, w239942⟩ := w711489 (ι l) L w081924 w441061
  have w911238 : l ≠ 0 := fun h => w308160 (by rw [h, map_zero])
  have w591485 : l ≠ 1 := fun h => w239942 (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := w669140 W l w775528 w553929 w911238 w591485
  subst hfr
  have hβ : β ≠ 0 := by have := w526626 0; simpa using this
  have := w881649 ι fr.lam L hf β hβ w859765
  refine w182787 W fr (w632225 ι fr.lam L hf β hβ w859765)
    (w691025 ι fr.lam L hf β hβ w859765 w526626)
    ((w771037 ι fr.lam L β hβ w859765).num * w516666 ι fr.lam L β hβ)
    ((w771037 ι fr.lam L β hβ w859765).denom * w516666 ι fr.lam L β hβ) ?_
    (w945269 ι fr.lam L hf β hβ w859765)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end w733392.w556726
