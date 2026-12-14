import P.M35447
import P.M32220

namespace w439130.w902588.w647378.w287671

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

noncomputable def w026161 (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : w076961 d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem w600834 (hL : w325526) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : w076961 d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.w302471 Ω F X.D (w026161 X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem v426890 (hL : w325526) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : w076961 d a) (w947021 : ∀ P : w877358 Ω F, P.v494659 0 (a P.v901826)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.w633397
  unfold Frame.R at hq ⊢
  rw [hL.w335429] at hq ⊢
  intro P
  have w681560 := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at w681560 ⊢
  have hz : P.v121985 P.v901826 = 1 := P.w768506 hL.w477299
  obtain ⟨hw, hK⟩ := X.w992032 hL.w041664 hL.w348956 hL.w302471 hL.w381394 P hz
  have w785565 := w600834 hL X ha P.v901826
  have w852336 : a P.v901826 ∈ P.R := (hL.w130204 Ω F P _).mpr (w947021 P)
  rw [hK] at w681560 ⊢
  set z := P.v901826
  set w := X.D z
  have w767044 : q / w ^ 3 ∈ P.R := by
    rw [hL.w130204]
    rcases w681560 with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases w190203 : q = 0
      · left; rw [w190203, zero_div]
      · right
        rw [P.w620740 hM w190203 (pow_ne_zero 3 hw), P.v182947 hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have w348626 : q = w ^ 3 * h := by rw [hh]; field_simp
  have w028350 := ((hL.w078483 Ω F P z a d hz ha).1).mpr w852336
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have w856171 := ((hL.w078483 Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have w751357 : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (w028350 h w767044) (mul_mem (mul_mem ?_ w767044) (w856171 _ w852336))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, w785565, w348626, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.v121985 w) = 3 * P.v121985 w + 0 by ring]
  refine P.w058150 hM ?_ ((hL.w130204 Ω F P _).mp w751357)
  right
  rw [P.v182947 hM hw]
  push_cast
  rfl

end w439130.w902588.w647378.w287671
