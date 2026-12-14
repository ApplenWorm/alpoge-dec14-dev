import P.M25305
import P.M96004
import P.M33039
import P.M28440

section

noncomputable section
namespace w403962.w820376.v625783
open NumberField IsDedekindDomain w820376.w552837
  w820376.w262670

namespace w998328

section Base
variable {L : Type} [Field L] [NumberField L]

def w099747 (w : w759676.w897378 L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 /
    (w759676.w481559 w (q : L) : ℝ)), by positivity⟩

theorem w099509 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) : 1 <
    w099747 w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast w262670.w129381.v456744 hw))

theorem w792292 {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) {y : L} (hy :
    y ≠ 0) :
    w.adicAbv (w099509 hw) y = (q : ℝ) ^ (-w759676.w397832 w q y) := by
  have w573381 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (w099509 hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow]
  have h1 : (WithZero.unzero w573381).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero w573381]
    rfl
  rw [h1, show ((w099747 w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (w759676.w481559 w (q : L) : ℝ))
      from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [w759676.w397832, w759676.w481559]
  push_cast
  ring

end Base

section w209100
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def w017176 (ψ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w q) :
    AbsoluteValue F ℝ :=
  (w.adicAbv (w099509 hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem w659237 (ψ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w
    q) {y : F} (hy : y ≠ 0) :
    w017176 ψ hw y = (q : ℝ) ^ (-w759676.w397832 w q (ψ y)) :=
  w792292 hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem w297129 (ψ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw :
    w759676.v367619 w q) :
    IsNonarchimedean (w017176 ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (w099509 hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem w990538 (ψ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619 w
    q) (z : ℚ) :
    w017176 ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (w759676.w481559 w (q : L) : ℝ) ≠ 0 :=
      by exact_mod_cast (w262670.w129381.v456744 hw).ne'
  rw [w659237 ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, w759676.w397832,
      w262670.w975868.w619190 hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem w589531 (ψ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw :
    w759676.v367619 w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (w017176 ψ hw y) = w759676.w397832 w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [w659237 ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end w209100

theorem w296840 (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤
    max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith

section w098372
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem w377735 {ψ : F →ₐ[ℚ] L} {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619
    w q) {P : w759676.w897378 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    w759676.w397832 w q (ψ y) = (w759676.w481559 P y : ℝ) / (w759676.w481559 P
        (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have w236690 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have w452736 : π ≠ 0 := (Valuation.ne_zero_iff _).1 w236690
  have w489351 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 w452736
  have key : ∀ z : F, z ≠ 0 → w759676.w481559 w (ψ z) = w759676.w481559 P z *
      w759676.w481559 w (ψ π) := by
    intro z hz
    have w483633 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ w759676.w481559 P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ w452736)
    have w463900 : WithZero.log (P.valuation F (z / π ^ w759676.w481559 P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div w483633 (zpow_ne_zero _ w236690), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [w759676.w481559]
    have w577635 : P.valuation F (z / π ^ w759676.w481559 P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), w463900,
          WithZero.exp_zero]
    have hwu := (w262670.w129381.w078073 hP hu).1 w577635
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have w772612 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 w489351
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ w772612),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show w759676.w481559 w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show w759676.w481559 w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have w347292 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < w759676.w481559 w (ψ π) := w262670.w818976.w840936 w w489351 ((hP
      π).1 w347292)
  have hq : w759676.w481559 w (q : L) = w759676.w481559 P (q : F) * w759676.w481559 w
      (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [w759676.w397832, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem w559102 {ψ : F →ₐ[ℚ] L} {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619
    w q) {P : w759676.w897378 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < w759676.w481559 P (q :
        F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (w262670.w129381.w058162 w q).2 hw.2
  exact w262670.w818976.w840936 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem w942988 (ψ : F →ₐ[ℚ] L) {w : w759676.w897378 L} {q : ℕ} (hw : w759676.v367619
    w q) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) :
    w759676.w173320 (w759676.w397832 w q) (ψ y) ≤ max (w759676.w397832 w q
        (ψ y)) (w759676.w397832 w q (ψ (1 - y))) := by
  unfold w759676.w173320
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply w296840
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : w017176 ψ hw y < 1 := by
    rw [w659237 ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : w017176 ψ hw (1 - y) < 1 := by
    rw [w659237 ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := w297129 ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end w098372

end w998328

open w998328 in
theorem w168761 : w998328 := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 w691869 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have w190203 : (0 : ℝ) < q := by linarith
  have w579870 : 0 < d := hd ▸ Module.finrank_pos
  have w775088 := w990538 ψ hw
  set A := w017176 ψ hw with hA
  have w889303 : ∀ f ∈ 𝒮, A (w481404 (w759676.w913974 d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [w775088]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 w691869 (Or.inl (w297129 ψ hw)) w889303
  have w132172 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = w759676.w397832 w q (ψ x₀) := w589531 ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = w759676.w397832 w q (ψ (1 - x₀)) :=
      w589531 ψ hw w132172
  have lc : -Real.logb q (A (w552837.v739766 x₀ u)) = w759676.w397832 w q (ψ (w552837.v739766 x₀
      u)) := w589531 ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos w132172
  have pc : 0 < A (w552837.v739766 x₀ u) := A.pos hs
  have hcusp := w942988 ψ hw hx0 hx1
  have w159613 : Real.logb q (min (A x₀) (A (1 - x₀))) ≤
      -max (w759676.w397832 w q (ψ x₀)) (w759676.w397832 w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (w759676.w397832 w q (ψ x₀)) (w759676.w397832 w q (ψ (1 -
        x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun w877104 => ?_, fun w877104 ρ hρ hcong w107972 P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, w775088, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero),
          padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg w190203.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have w463900 := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow,
        Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow w190203 hq.ne'] at w463900
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 w877104 w775088
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, w659237 ψ hw hx0]
      simp [w759676.w397832, w759676.w481559, w107972]
    have hlt := (h2 q hw.1 w877104 w775088).2 ρ hρ hcong hA1
    have hpos : 0 < w759676.w397832 w q (ψ (w552837.v739766 x₀ u)) := by
      rw [hA, w659237 ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have w158248 : (0 : ℝ) < w759676.w481559 P (q : F) := by exact_mod_cast w559102 hw hP
    rw [w377735 hw hP hs] at hpos ⊢
    have hPs : 0 < w759676.w481559 P (w552837.v739766 x₀ u) :=
        by exact_mod_cast (div_pos_iff_of_pos_right w158248).1 hpos
    have w174121 : (1 : ℝ) ≤ w759676.w481559 P (w552837.v739766 x₀ u) :=
        by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right w174121 w158248.le

end w403962.w820376.v625783
