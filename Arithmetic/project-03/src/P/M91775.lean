module
public import P.M75674
public import P.M06728
public import P.M53012

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] {M : w794575 p k K A} {x y : A} {G : (w274735 p k)[X][Y]}

theorem w553922 (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.v645221 x = 0)
    (Q : (w274735 p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (w333576 G)) ^ p * φ.v645221 (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (w060111 G Q) := by
  have hx : φ.hom x = w742607 (M.red x) := by
    rw [w211491 hφ, φ.w312609]
  have key : ∀ P : (w274735 p k)[X][Y], φ.v645221 (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (w195242 P) +
        aevalAeval (M.red x) (M.red y) (derivative (w333576 P)) ^ p * φ.v645221 y := by
    intro P
    rw [w789119.v645221, φ.w937409, hx, w913369, φ.w312609]
    rfl
  have h0 := key G
  rw [hG, w789119.v645221, map_zero, w441189] at h0
  rw [key Q, w060111, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (w333576 Q))) ^ p * h0

theorem w304832 {d : Derivation k K K} (hd : d M.v929462 = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (w274735 p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.v645221 x' = 0) :
    ψ.v645221 x * aevalAeval (M.red x) (M.red y) (w134753 (w333576 G) (w333576 den) (w333576 num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (w306567 G num den) := by
  obtain ⟨φ, hφ⟩ := M.w603344 hx
  have w793207 : aevalAeval (M.red x) (M.red y) (w333576 G) = 0 := by
    rw [← M.w920808, hG, map_zero]
  have e1 := w553922 hG hφ num
  have e2 := w553922 hG hφ den
  have w694113 := φ.w287647 x' (aevalAeval x y den)
  rw [h, M.w920808] at w694113
  have w033666 : M.red x' * aevalAeval (M.red x) (M.red y) (w333576 den) =
      aevalAeval (M.red x) (M.red y) (w333576 num) := by
    rw [← M.w920808, ← M.w920808, ← map_mul, h]
  have w574061 := M.w947995 hd φ ψ x
  have w727708 := M.w947995 hd φ ψ x'
  rw [hφ, sub_zero] at w574061
  rw [hψ] at w727708
  set g := aevalAeval (M.red x) (M.red y) (derivative (w333576 G))
  set w962158 := aevalAeval (M.red x) (M.red y) (w333576 den)
  set w536022 := aevalAeval (M.red x) (M.red y) (w333576 num)
  set ξ := M.red x'
  have hl : d w536022 = ξ * d w962158 + w962158 * d ξ := by
    rw [← w033666, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := w702420 d w793207 (w333576 num)
  have hd' := w702420 d w793207 (w333576 den)
  have w586233 : aevalAeval (M.red x) (M.red y) (w134753 (w333576 G) (w333576 den) (w333576 num)) *
      d (M.red x) = g * w962158 ^ 2 * d ξ := by
    simp only [w134753, map_sub, map_mul]
    linear_combination w962158 * hn - w536022 * hd' + g * w962158 * hl + g * d w962158 * w033666
  have w525475 := congrArg (· ^ p) w586233
  have w096164 := congrArg (· ^ p) w033666
  rw [w306567, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (w134753 (w333576 G) (w333576 den) (w333576 num))) ^ p * w574061
      + (ψ.v645221 M.coord - φ.v645221 M.coord) * w525475 - g ^ p * w962158 ^ p * w962158 ^ p * w727708 - w962158 ^ p * e1
      + w536022 ^ p * e2 + g ^ p * w962158 ^ p * w694113 + g ^ p * φ.v645221 (aevalAeval x y den) * w096164

end w439130.w250134
