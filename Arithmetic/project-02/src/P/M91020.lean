import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w310181 (hC : w620385) (P : w877358 k F) {z : F}
    (hz : P.v121985 z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.v511322] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem w719005 (hX : w491458) (hR : w420554) (P : w877358 k F) {t : F}
    (ht : P.v121985 t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.v494659 0 f) :
    P.v494659 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem w300978 (hX : w491458) (hO : w259040) (hM : w458836)
    (hE : w540610) (hC : w620385) (hR : w420554) (Φ : Frame k F) (P : w877358 k F) {z t : F}
    (hz : P.v121985 z = 1) (ht : P.v121985 t = 1) : P.v121985 (Φ.D z) = P.v121985 (Φ.D t) := by
  obtain ⟨w063846, w378312⟩ := hE k F t (w310181 hC P ht)
  obtain ⟨w094225, hDz⟩ := hE k F z (w310181 hC P hz)
  have hΦ : Φ.D z = Φ.D t * w063846 z := by
    conv_lhs => rw [hO k F w063846 Φ.D t w378312]
    rw [Derivation.smul_apply, smul_eq_mul]
  have w728137 : w063846 z * w094225 t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F w094225 w063846 z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, w378312]
  have w333658 : w063846 z ≠ 0 := left_ne_zero_of_mul_eq_one w728137
  have w846707 : w094225 t ≠ 0 := right_ne_zero_of_mul_eq_one w728137
  have w101753 : P.v494659 0 (w063846 z) :=
    w719005 hX hR P ht w063846 w378312 (Or.inr (by rw [hz]; norm_num))
  have hgt : P.v494659 0 (w094225 t) :=
    w719005 hX hR P hz w094225 hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.v121985 (w063846 z) + P.v121985 (w094225 t) = 0 := by
    rw [← hM k F P _ _ w333658 w846707, w728137, P.v976526 hM]
  have h1 := (P.w428718 w333658).mp w101753
  have h2 := (P.w428718 w846707).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.w489988 hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 w333658]
  omega

theorem w485323 : w179398 := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [v211053.w436091 _ (hF k F Φ)]
  rw [w300978 hX hO hM hE hC hR Φ P (P.w768506 hP) hz]

end w439130.w902588
