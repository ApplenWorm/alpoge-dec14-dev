import P.M89658
import P.M40766
import P.M78089
import P.M19127
import P.M69696
import P.M88122
import P.M00188
import P.M07387
import P.M65838
import P.M99878
import P.M59505
import P.M10674

open scoped NNReal
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w903466

private theorem w091283 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w443053 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (w450000 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (w291978 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have w099518 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs w450000
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have w579066 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg w450000 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have w759457 : k * e ≤ k := mul_le_of_le_one_right w450000 e1
  have w441559 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have w527969 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem w468892 : w609971 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp w513829 hδ hdist hb hX hY
  show (k : ℝ) * A.w389865 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * w530770 (w560912.v777704 T).w219048 x.w219048 + (k : ℝ) ^ 2 / 2 + δ * (2 * w225675 x.w219048 + k))
  have hX' : -A.w781854 q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X := hX
  have hY' : A.w781854 q Λ x ≤ Y := hY
  have w598814 : Real.log q * dist p Λ ≤ J * (w225675 x.w219048 + δ) := hdist
  have hb' : Real.log q * (A.v132842 q).b x Λ + J * w225675 x.w219048 ^ 2 - δ * J * w225675 x.w219048 ≤ Real.log q * (A.v132842 q).b x p := by
    rw [← w206583]; exact hb
  have hI : A.w152852 ((k : ℝ≥0) • w560912.v777704 T) := (v166225.w152852.v777704 hT).smul _
  have hIR : w904492.w327685 ((k : ℝ≥0) • w560912.v777704 T) R :=
    ((w075803.w885143.w211319 T).smul k).mono (by simpa using hk)
  have hind : A.w781854 q p ((k : ℝ≥0) • w560912.v777704 T) = -((k : ℝ) * A.w389865 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have w046396 : A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤
      A.w781854 q p x + A.w781854 q p ((k : ℝ≥0) • w560912.v777704 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • w560912.v777704 T) R hp hR hx hI hxR hIR
  have hlip : |A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) - A.w781854 q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T)| ≤
      Real.log q * (w225675 (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 * dist p Λ) :=
    (hB.w994276 q p Λ hp hΛ).2.1 _
  have w760735 := (abs_le.1 hlip).1
  have hxp : A.w781854 q p x = A.w781854 q Λ x + Real.log q * ((A.v132842 q).b x Λ - (A.v132842 q).b x p) := by
    unfold v166225.w781854; ring
  have e1 : w225675 (w560912.v777704 T).w219048 ≤ 1 := by
    have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
    have w694196 := (w075803.w885143.w211319 (M := A.M) T).w694196.w847700 (Nat.cast_nonneg _) hm.le
    exact (w560912.w257955 hm _).trans (by simpa using w694196)
  have hV : (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 = x.w219048 ⊞₂ (k : ℝ≥0) • (w560912.v777704 T).w219048 := by
    rw [← w091283, w560912.w500733]
  have w291978 : w225675 (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 ^ 2 =
      w225675 x.w219048 ^ 2 + (k : ℝ) ^ 2 * w225675 (w560912.v777704 T).w219048 ^ 2 + 2 * ((k : ℝ) * w530770 (w560912.v777704 T).w219048 x.w219048) := by
    rw [hV, w909958, w889675, w659468, w044525 x.w219048, NNReal.coe_natCast, mul_pow]
  have hcs : w530770 (w560912.v777704 T).w219048 x.w219048 ≤ w225675 x.w219048 * w225675 (w560912.v777704 T).w219048 :=
    (le_abs_self _).trans ((w248048 _ _).trans_eq (mul_comm _ _))
  set a := w225675 x.w219048
  set v := w225675 (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048
  set e := w225675 (w560912.v777704 T).w219048
  set s := w530770 (w560912.v777704 T).w219048 x.w219048
  have a0 : 0 ≤ a := w603083 _
  have v0 : 0 ≤ v := w603083 _
  have e0 : 0 ≤ e := w603083 _
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := w443053 a0 v0 e0 e1 w450000 hδ w291978 (by rw [mul_comm]; exact hcs)
  have w579496 := mul_le_mul_of_nonneg_left key w513829
  have w672845 := mul_le_mul_of_nonneg_left w598814 v0
  have w984379 : A.w781854 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have w525143 : -A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X + v * (J * (a + δ)) := by linarith
  have w312687 : (k : ℝ) * A.w389865 q p T ≤
      A.w781854 q p x - A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) + C * R * Real.log (2 * R) := by linarith
  linarith

end w439130.w906888.w682013.v992012
