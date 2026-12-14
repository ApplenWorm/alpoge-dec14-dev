module

public import P.M97387
public import P.M27767
import P.M93060
import P.M19347
import P.M88122
import P.M63302
import P.M17862

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

theorem w241890 (Z : w507421 B ι R) (y z : M.F) :
    dist (Z.w420401 (y ⊞₂ z)) (Z.w420401 y ⊞₂ Z.w420401 z) ^ 2 ≤
      2 * (w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 - w530770 y.w219048 z.w219048) := by
  have hM : w357961.v296260 (M.Sub Unit) = 1 := w322504.w948958.trans B.w136977
  have hR : w357961.v296260 (R.Sub Unit) = 1 := w322504.w948958.trans Z.w955167
  obtain ⟨m1, n1⟩ := Z.w194888 y
  obtain ⟨w066881, w570428⟩ := Z.w194888 z
  obtain ⟨-, w074350⟩ := Z.w194888 (y ⊞₂ z)
  rw [w560912.w401340 hR, w560912.w401340 hM, m1, w066881]
  have w674330 := Z.w191662 (y ⊞₂ z) y
  have w399631 := Z.w191662 (y ⊞₂ z) z
  have w514551 := w828581 (Z.w420401 (y ⊞₂ z)) (Z.w420401 y) (Z.w420401 z)
  have e1 := w539883.w319931 y z
  have e2 := w539883.w319931 z y
  rw [w661912 z y] at e2
  have w747348 := w909958 y z
  have w583709 := w909958 (Z.w420401 y) (Z.w420401 z)
  rw [n1, w570428] at w583709
  have d := v758105 (Z.w420401 (y ⊞₂ z)) (Z.w420401 y ⊞₂ Z.w420401 z)
  rw [w074350] at d
  have c1 := w044525 (y ⊞₂ z) y
  have c2 := w044525 (y ⊞₂ z) z
  have w915672 := w044525 z y
  nlinarith

theorem w590532 (Z : w507421 B ι R) {w y z : M.F} (hw : w.v463997 = 0) (hy : y.v463997 = 0) (hz : z.v463997 = 0) :
    B.v485645.b w (B.v485645.v885041 y) + w530770 w z -
        w225675 w * √(2 * (w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 - w530770 y z + 2 * w225675 z)) ≤
      B.v485645.b w (B.v485645.v885041 (y ⊞₂ z)) := by
  have hb := w883580.w639156 B.v485645 hw hy hz
  have hu := v640539.w337537 Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, w883580.w738729 hz] at hu
  have c1 := w044525 (Z.w420401 z).w219048 (Z.w420401 y).w219048
  have c2 := w044525 z y
  have hd : 2 * w883580.w316019 B.v485645 z y ≤ 2 * (w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 - w530770 y z + 2 * w225675 z) := by
    unfold w883580.w316019
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (w603083 w)
  linarith

theorem w944629 (Z : w507421 B ι R) {y y' : M.F} (hy : y.v463997 = 0) (hy' : y'.v463997 = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.v485645.v885041 (t₀ • y)) (B.v485645.v885041 (t₀ • y')) ≤ w) :
    dist (Z.w420401 y) (Z.w420401 y') ^ 2 ≤ w225675 y' ^ 2 - w225675 y ^ 2 + 2 * w225675 y * (w + 2) / t₀ := by
  have w846707 : (0 : ℝ) < t₀ := ht
  have w722735 : (t₀ • y).v463997 = 0 := by rw [w560912.w064075, hy, mul_zero]
  have w197122 : (t₀ • y').v463997 = 0 := by rw [w560912.w064075, hy', mul_zero]
  have h1 := (B.v485645.w429547 y (t₀ • y)).1
  rw [w883580.w738729 hy, w883580.w738729 w722735, w659468, w206583] at h1
  have h2 := w883580.w091262 B.v485645 hy (B.v485645.w453492 (t₀ • y) (t₀ • y)).2.1
    (B.v485645.w453492 (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := v640539.w337537 Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.w194888 y
  obtain ⟨w066881, w570428⟩ := Z.w194888 y'
  rw [w883580.w738729 hy, w883580.w738729 (m1.trans hy), w883580.w738729 (w066881.trans hy')] at h3
  have d := v758105 (Z.w420401 y) (Z.w420401 y')
  rw [n1, w570428] at d
  have hw' := mul_le_mul_of_nonneg_left hw (w603083 y)
  have key : (t₀ : ℝ) * w225675 y ^ 2 ≤ t₀ * w530770 (Z.w420401 y) (Z.w420401 y') + w225675 y * w + 2 * w225675 y := by linarith
  set X := 2 * w225675 y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * w225675 y * (w + 2) := by rw [hX]; field_simp
  have w475049 : 0 ≤ w530770 (Z.w420401 y) (Z.w420401 y') - w225675 y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc w846707
    nlinarith
  linarith

theorem w337433 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {y z : w560912 𝔏} (hy : y.v463997 = 0) (hz : z.v463997 = 0)
    (n : v.T.tow738040.X) (hn : v.w907786 n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n v887503.o ^ 2 / (2 * t) -
        (w883580.w316019 v ((2 * t) • y) ((2 * t) • z) + w883580.w316019 v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        w225675 (y ⊞₂ z) *
          √((w883580.w316019 v ((2 * t) • y) ((2 * t) • z) + w883580.w316019 v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with w333378
  set Y := (2 * t) • y with hY
  set w996839 := (2 * t) • z with w512847
  set Δ := w883580.w316019 v Y w996839 + w883580.w316019 v w996839 Y with hΔ
  have w846707 : (0 : ℝ) < t := ht
  have w556062 : Y.v463997 = 0 := by rw [hY, w560912.w064075, hy, mul_zero]
  have w435328 : w996839.v463997 = 0 := by rw [w512847, w560912.w064075, hz, mul_zero]
  have w387345 : s.v463997 = 0 := by rw [w333378, w560912.w115079, hy, hz, add_zero]
  have w723505 : (t • s).v463997 = 0 := by rw [w560912.w064075, w387345, mul_zero]
  have w117673 : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : w281695 Y w996839 (1 / 2) = t • s := by
    rw [w918220 _ _ w117673]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, w512847, smul_smul, smul_smul, h3, w333378, w658576]
  have w166854 := (v.w429547 Y Y).2 n hn
  have w182151 := (v.w429547 w996839 w996839).2 n hn
  rw [w883580.w738729 w556062] at w166854
  rw [w883580.w738729 w435328] at w182151
  have w397505 : v.b Y n = 2 * t * v.b y n := by
    have h := v.w110835 (2 * t) 0 y n
    rw [w560912.w352774] at h
    rw [hY, h]
    push_cast
    ring
  have w527074 : v.b w996839 n = 2 * t * v.b z n := by
    have h := v.w110835 (2 * t) 0 z n
    rw [w560912.w352774] at h
    rw [w512847, h]
    push_cast
    ring
  have w370372 : w225675 Y = 2 * t * w225675 y := by rw [hY, w889675]; push_cast; ring
  have w971215 : w225675 w996839 = 2 * t * w225675 z := by rw [w512847, w889675]; push_cast; ring
  rw [w397505, w370372] at w166854
  rw [w527074, w971215] at w182151
  have w305834 : dist Y w996839 = 2 * t * dist y z := by rw [hY, w512847, w903466.v039638]; push_cast; ring
  have w028350 := w883580.v959090 v w556062 w435328
  rw [w305834] at w028350
  have w621878 := w773463 (v.v885041 Y) (v.v885041 w996839) n w117673
  have w101366 : dist (v.v885041 (t • s)) (v.v885041 Y) ≤ dist (t • s) Y := by
    have h := (v.w453492 (t • s) Y).1
    rwa [w883580.w738729 w723505, w883580.w738729 w556062] at h
  have w455624 : dist (v.v885041 (t • s)) (v.v885041 w996839) ≤ dist (t • s) w996839 := by
    have h := (v.w453492 (t • s) w996839).1
    rwa [w883580.w738729 w723505, w883580.w738729 w435328] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y w996839 ^ 2 := by
    have h := w773463 Y w996839 Y w117673
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist w996839 (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y w996839 ^ 2 := by
    have h := w773463 Y w996839 w996839 w117673
    rw [dist_self, hG, dist_comm w996839 Y] at h
    nlinarith [h]
  have w955569 : dist (v.v885041 (t • s)) (v.v885041 Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y w996839 ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg w101366 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have w098041 : dist (v.v885041 (t • s)) (v.v885041 w996839) ^ 2 ≤ (1 / 2) ^ 2 * dist Y w996839 ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg w455624 2
    rw [dist_comm (t • s) w996839] at h
    linarith
  rw [w305834] at w955569 w098041
  have w929205 := w773463 (v.v885041 Y) (v.v885041 w996839) (v.v885041 (t • s)) w117673
  have w121947 : 0 ≤ Δ := add_nonneg (w883580.w992500 v w556062 w435328) (w883580.w992500 v w435328 w556062)
  have hA : dist (v.v885041 (t • s)) (w281695 (v.v885041 Y) (v.v885041 w996839) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [w929205, w028350, w955569, w098041]
  have hd : dist (v.v885041 (t • s)) (w281695 (v.v885041 Y) (v.v885041 w996839) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.w429547 s (t • s)).1
  rw [w883580.w738729 w387345, w883580.w738729 w723505, w659468, w206583] at hbs
  have w111912 := (v.w453492 (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (w883580.w091262 v w387345 hn w111912)).1
  have w631905 := dist_triangle n (w281695 (v.v885041 Y) (v.v885041 w996839) (1 / 2)) (v.v885041 (t • s))
  have hdc := dist_comm (w281695 (v.v885041 Y) (v.v885041 w996839) (1 / 2)) (v.v885041 (t • s))
  have hs0 := w603083 s
  have w396298 : dist n (v.v885041 (t • s)) ≤ dist n (w281695 (v.v885041 Y) (v.v885041 w996839) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left w396298 hs0
  have w603763 : w225675 s ^ 2 = 2 * w225675 y ^ 2 + 2 * w225675 z ^ 2 - dist y z ^ 2 := by
    have h1 := w909958 y z
    have h2 := v758105 y z
    rw [w333378]
    linarith
  set A := dist n (w281695 (v.v885041 Y) (v.v885041 w996839) (1 / 2)) with w948971
  have A2 : A ^ 2 ≤ dist n v887503.o ^ 2 + t ^ 2 * w225675 s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have w454102 : (t : ℝ) ^ 2 * w225675 s ^ 2 = 2 * t ^ 2 * w225675 y ^ 2 + 2 * t ^ 2 * w225675 z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [w603763]; ring
    rw [hΔ]
    linarith [w621878, w166854, w182151, w028350, w454102]
  have am : 2 * t * (w225675 s * A) ≤ t ^ 2 * w225675 s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * w225675 s - A)]
  set w778853 := dist n v887503.o ^ 2 / (2 * (t : ℝ)) with hX1
  set w468464 := Δ / (4 * (t : ℝ)) with hX2
  have e1 : w778853 * (2 * t) = dist n v887503.o ^ 2 := by rw [hX1]; field_simp
  have e2 : w468464 * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : w225675 s * A ≤ t * w225675 s ^ 2 + w778853 - (v.b y n + v.b z n) + w468464 := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc w846707
    linarith
  linarith

theorem w607995 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {u z : w560912 𝔏} (hu : u.v463997 = 0) (hz : z.v463997 = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : w883580.w316019 v u (r • z) ≤ e) :
    w883580.w316019 v z u ≤ e * (1 / r + w225675 z / w225675 u) + r * w225675 z ^ 2 / 2 := by
  have w505982 : (r • z).v463997 = 0 := by rw [w560912.w064075, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (w883580.w992500 v hu w505982).trans he
  have hvu := (v.w453492 u u).2.1
  have w483633 := (v.w453492 (r • z) (r • z)).2.1
  have hB := (v.w429547 (r • z) (r • z)).2 (v.v885041 u) hvu
  rw [v.w128974, w883580.w738729 hu, w883580.w738729 w505982, w889675] at hB
  have hbs : v.b (r • z) (v.v885041 u) = r * v.b z (v.v885041 u) := by
    have h := v.w110835 r 0 z (v.v885041 u)
    rwa [w560912.w352774] at h
  rw [hbs] at hB
  have hL := w883580.w091262 v hu w483633 hvu
  have hL' := (abs_le.mp hL).1
  rw [w883580.w775584 v hu] at hL'
  rw [dist_comm (v.v885041 (r • z)) (v.v885041 u)] at hL'
  unfold w883580.w316019 at he ⊢
  rw [w659468] at he
  rw [w044525 z u]
  have key : 2 * r * (v.b z (v.v885041 u) - w530770 u z) ≤ 2 * e + r ^ 2 * w225675 z ^ 2 := by
    linarith [sq_nonneg (w225675 u - dist (v.v885041 u) (v.v885041 (r • z)))]
  have t1 : v.b z (v.v885041 u) - w530770 u z ≤ e / r + r * w225675 z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (w225675 z / w225675 u) := mul_nonneg e0 (div_nonneg (w603083 z) (w603083 u))
  have w823203 : e * (1 / r + w225675 z / w225675 u) = e / r + e * (w225675 z / w225675 u) := by ring
  linarith

theorem w747061 {K : Type} [Field K] {N : w322504.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ w225675 k) (hk : w225675 k ^ 2 - δ ≤ w530770 ξ k) (hα : w530770 α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    w530770 ξ ζ ≤ w530770 k ζ + w225675 ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : w530770 ξ ζ + t' * w530770 ξ k ≤ w530770 ξ (ζ ⊞₂ t' • k) := by
    have h := w828581 ξ ζ (t' • k)
    rwa [w659468] at h
  have h2 : w530770 ξ (ζ ⊞₂ t' • k) - w530770 α (ζ ⊞₂ t' • k) ≤ w225675 (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := w000746 (ζ ⊞₂ t' • k) ξ α
    rwa [w044525 (ζ ⊞₂ t' • k) ξ, w044525 (ζ ⊞₂ t' • k) α] at h
  have h3 : w225675 (ζ ⊞₂ t' • k) ^ 2 = w225675 ζ ^ 2 + (t' : ℝ) ^ 2 * w225675 k ^ 2 + 2 * t' * w530770 k ζ := by
    rw [w909958, w889675, w659468, w044525 ζ k]
    ring
  have h4 : w225675 (ζ ⊞₂ t' • k) * dist ξ α ≤ w225675 (ζ ⊞₂ t' • k) * w225675 k :=
    mul_le_mul_of_nonneg_left hd (w603083 _)
  have h5 : 2 * t' * (w225675 (ζ ⊞₂ t' • k) * w225675 k) ≤ w225675 (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * w225675 k ^ 2 := by
    nlinarith [sq_nonneg (w225675 (ζ ⊞₂ t' • k) - t' * w225675 k)]
  have w911673 : (t' : ℝ) * (w225675 k ^ 2 - δ) ≤ t' * w530770 ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : w530770 ξ ζ ≤ 2 * t' * δ + w225675 (ζ ⊞₂ t' • k) * w225675 k - t' * w225675 k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * w530770 ξ ζ ≤ 2 * t' * (w530770 k ζ + 2 * t' * δ) + w225675 ζ ^ 2 := by nlinarith
  have e : w225675 ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = w225675 ζ ^ 2 := by field_simp
  nlinarith

end w920300.w379801
