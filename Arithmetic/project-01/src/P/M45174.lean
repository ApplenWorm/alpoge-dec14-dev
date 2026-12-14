import Mathlib
import P.M72305

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.V.w953727

noncomputable section

section w816080

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def w281588 : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem w055250 (z : ℂ) : z ∈ (w281588 L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, w281588]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def w934171 : L.lattice ≃ (w281588 L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (w055250 L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (w055250 L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem w662064 (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (w281588 L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (w934171 L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [w934171, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem w321080 (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (w281588 L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (w934171 L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [w934171, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem w301199 (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (w281588 L β hβ).lattice :=
  fun z hz => (w055250 L β hβ z).mpr (h z hz)

end w816080

end

end w733392.w556726.w772494

namespace w733392.w556726.w772494

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.V.w953727

noncomputable section

section w296332

variable (l : ℂ) (L : PeriodPair) (hf : w069397 L (v150566 l) = f l) (β : ℂ)

def w881134 (P : (w651222 l).toAffine.Point) : (w651222 l).toAffine.Point :=
  w582343 L (v150566 l) (w651222 l) (β * ((w317708 l L hf).2.2 P).choose)

theorem w745094 (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    w881134 l L hf β (w582343 L (v150566 l) (w651222 l) z) = w582343 L (v150566 l) (w651222 l) (β * z) := by
  obtain ⟨w081924, w441061, hsurj⟩ := w317708 l L hf
  have hc := (hsurj (w582343 L (v150566 l) (w651222 l) z)).choose_spec
  unfold w881134
  rw [w183808 l L w081924 w441061] at hc ⊢
  rw [← mul_sub]
  exact w859765 _ hc

def v054334 (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (w651222 l).toAffine.Point →+ (w651222 l).toAffine.Point :=
  AddMonoidHom.mk' (w881134 l L hf β) (by
    intro P Q
    obtain ⟨w081924, w441061, hsurj⟩ := w317708 l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← w081924, w745094 l L hf β w859765, w745094 l L hf β w859765, w745094 l L hf β w859765, mul_add,
      w081924])

theorem w328829 (w859765 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    v054334 l L hf β w859765 (w582343 L (v150566 l) (w651222 l) z) = w582343 L (v150566 l) (w651222 l) (β * z) :=
  w745094 l L hf β w859765 z

end w296332

end

end w733392.w556726.w772494

namespace w733392.w556726

open Polynomial WeierstrassCurve.Affine w733392.w556726.U w733392.w556726.w772494 w733392.V.w953727

theorem w097021 : w733392.w556726.U.w773039 := by
  intro l L hf β hβ w859765
  obtain ⟨w081924, w441061, hsurj⟩ := w317708 l L hf
  obtain ⟨w308160, w239942⟩ := w711489 l L w081924 w441061
  set L' := w281588 L β hβ with hL'
  have w257914 := w301199 L β hβ w859765
  have hfin := w357805 l L L' w081924 w441061 w257914
  set w217210 := w711415 L L' (v150566 l) (w651222 l) with w376090
  refine ⟨v054334 l L hf β w859765, w328829 l L hf β w859765, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (w733392.V.w248530 l w217210 + algebraMap ℂ (RatFunc ℂ) (v150566 l / 3)) - algebraMap ℂ (RatFunc ℂ) (v150566 l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (w713356 l w217210).toFinset, (X - C (w972207 T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, w252782⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have w811480 : z ∉ L.lattice := by
    intro hm
    rw [(w441061 z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := w033038 l L w441061 z w811480
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have w799983 : z ∉ L'.lattice := by
    intro hm
    apply w252782
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := w582343 L (v150566 l) (w651222 l) z)
    · rw [w936675]
      refine ⟨(w226711 l L L' w081924 _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact w811480 ((w441061 z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have w419629 : β * z ∉ L.lattice := fun hm => w799983 ((w055250 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := w033038 l L w441061 (β * z) w419629
  have hSC : ∀ T ∈ w217210, w582343 L (v150566 l) (w651222 l) z ≠ w733392.V.w910061 l ℂ T := by
    intro T hT he
    rw [w986343] at he
    obtain ⟨w, hw, rfl⟩ := (w226711 l L L' w081924 T).mp hT
    have := (w183808 l L w081924 w441061 z w).mp he
    exact w799983 (by have h3 := L'.lattice.add_mem (w257914 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, w036682⟩ := w355885 l w217210 (w582343 L (v150566 l) (w651222 l) z) hSC
  have hrep := w459776 l w217210 (w972207 (w582343 L (v150566 l) (w651222 l) z)) (fun T hT => (w036682 T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have w000881 := hrep.v944032.1
  obtain ⟨p, q, hq, w221785, w573381, -⟩ := hrep
  rw [e1] at hq w573381 w000881
  simp only [w972207] at hq w573381 w000881
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  have w574969 : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (v150566 l / 3) * q) - C (v150566 l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, w221785]
    have := w931142 w190203
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have w642067 := w958458 (RingHom.id ℂ) (w229205 L (v150566 l) z)
    (C (β⁻¹ ^ 2) * (p + C (v150566 l / 3) * q) - C (v150566 l / 3) * q) q hq
  rw [← w574969] at w642067
  have ha := (w930639 l L L' hf w257914).2 z w799983
  have w491813 : w229205 L (v150566 l) (β * z) =
      (R.num * D).eval (w229205 L (v150566 l) z) / (R.denom * D).eval (w229205 L (v150566 l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ w252782]
    have w694113 : RatFunc.eval (RingHom.id ℂ) (w229205 L (v150566 l) z) R =
        R.num.eval (w229205 L (v150566 l) z) / R.denom.eval (w229205 L (v150566 l) z) := rfl
    rw [← w694113, w642067]
    rw [← w376090, w000881, w573381] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show w229205 L (v150566 l) (β * z) = PeriodPair.weierstrassP L (β * z) - v150566 l / 3 from rfl,
      w662064 L β hβ z, ← hL']
    generalize eval (w229205 L (v150566 l) z) p = P0 at *
    generalize eval (w229205 L (v150566 l) z) q = w828684 at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / w828684 + v150566 l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨w904413 L (β * z), w491813 ▸ h2, ?_⟩
  have w791086 : w582343 L (v150566 l) (w651222 l) z = Point.some _ _ h := e1
  rw [← w791086, w328829 l L hf β w859765, e2]
  simp only [Point.some.injEq, and_true]
  exact w491813

end w733392.w556726
