import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

namespace w920342

variable {k : Type} [Field k] [w030724 k (RatFunc k)]

private theorem w469298 (hC : w620385) {P : w877358 k (RatFunc k)}
    (hP : P.v121985 RatFunc.X = -1) (c : k) : (RatFunc.X : RatFunc k) ≠ algebraMap k (RatFunc k) c := by
  intro h
  rw [h] at hP
  by_cases hc : c = 0
  · rw [hc, map_zero, w877358.v511322] at hP
    exact absurd hP (by norm_num)
  · rw [hC k (RatFunc k) P c hc] at hP
    exact absurd hP (by norm_num)

private theorem w348929 (hK : w742985) (hM : w458836) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : w877358 k (RatFunc k)} (hP : P.v121985 RatFunc.X = -1) :
    Φ.K P = -2 := by
  have w966046 : (RatFunc.X : RatFunc k) ≠ 0 := by
    intro h
    rw [h, w877358.v511322] at hP
    exact absurd hP (by norm_num)
  have hz : P.v121985 (RatFunc.X : RatFunc k)⁻¹ = 1 := by
    rw [P.w926864 hM w966046, hP]; rfl
  rw [hK k (RatFunc k) Φ P _ hz, Derivation.leibniz_inv, ← hx, Φ.hD, smul_eq_mul, mul_one, hx,
    P.v755959 hM, P.v182947 hM (inv_ne_zero w966046), hz]
  norm_num

private theorem w542719 (hK : w742985) (hM : w458836) (Φ : Frame k (RatFunc k))
    (hx : Φ.x = RatFunc.X) {P : w877358 k (RatFunc k)} {a : k}
    (hP : P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) : Φ.K P = 0 := by
  rw [hK k (RatFunc k) Φ P _ hP, map_sub, Derivation.map_algebraMap, sub_zero, ← hx, Φ.hD,
    P.v976526 hM]
  rfl

end w920342

theorem w433447 : w120990 := by
  intro w941219 hPl w498103 hK hM _hA hC w377546 w614696 w617340 k _ _ _
  have : w030724 k (RatFunc k) := w941219 k
  refine ⟨this, ?_⟩
  obtain ⟨w264725, -, ⟨Pinf, w131098, huniq⟩⟩ := hPl k
  obtain ⟨D, hD⟩ := w617340 k (RatFunc k) RatFunc.X (w920342.w469298 hC w131098)
  let Φ : Frame k (RatFunc k) := ⟨RatFunc.X, D, hD⟩
  have w000213 : Φ.K = Finsupp.single Pinf (-2) := by
    ext P
    by_cases hP : P = Pinf
    · subst hP
      rw [Finsupp.single_eq_same]
      exact w920342.w348929 hK hM Φ rfl w131098
    · rw [Finsupp.single_eq_of_ne hP]
      rcases w264725 P with ⟨a, ha⟩ | h
      · exact w920342.w542719 hK hM Φ rfl ha
      · exact absurd (huniq P h) hP
  have h := w498103 k (RatFunc k) Φ
  rw [w000213, v211053.v957260, Finsupp.sum_single_index rfl] at h
  omega

end w439130.w902588
