module
public import P.M81353

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {sc : w816080}

set_option maxHeartbeats 800000 in
theorem w178017.w514595.w818889 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    {X : w131897 → ZMod q} (hX : w369767 X) :
    |w530770 (J.Y X) (w851296 w.A.tow058570 X) - w604244 sc.n a| ≤ 100 * sc.e * sc.T := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w251178 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  have w689903 : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt w404670.le
  have w659897 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have w941848 : 1 ≤ √sc.T := by linarith
  have w729097 : √sc.T ≤ sc.T / 10 := by nlinarith
  have w142431 : Real.log q ≤ sc.T := J.w221366
  have hH : H X = Real.log q := by rw [w369767.H hX, ZMod.card]
  have w392273 : w225675 (w851296 w.A.tow058570 X) ^ 2 = Real.log q := by rw [w761826 hX.1, hH]
  have w563214 : 0 ≤ Real.log q := by rw [← w392273]; positivity
  have w671926 : 0 ≤ w225675 (J.Y X) := w603083 _
  have hA : w225675 (J.Y X) ≤ 2 * √sc.T := J.w847700 w hX
  have w646646 : 0 ≤ w604244 sc.n a := by
    unfold w604244
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have w160928 : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ w404670 (by norm_num)]; nlinarith
  have hN : sc.ω.w953472 sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists _ hN (by linarith)
  obtain ⟨E, h1, hE⟩ := J.w331730 w hX hP hQ
  have w822755 : w225675 (w851296 (w.A.res P) X) ^ 2 = Real.log q := by rw [w761826 hX.1, hH]
  have w366749 : w225675 (w851296 (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [w822755]; exact w142431))
  have w418967 := v746865.w191662 P (J.Y X) (w851296 w.A.tow058570 X)
  rw [w405871 P hX.1, w044525 (w.A.w420401 P (J.Y X))] at w418967
  have w399197 := w000746 (w851296 (w.A.res P) X) (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E)
  have w728137 : w225675 (w851296 (w.A.res P) X) * dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul w366749 h1 dist_nonneg (by positivity)
  have w190548 : (w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) w160928 (by positivity) (by positivity)
  have w987993 := abs_le.mp hE
  have w957859 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right w729097 he.le
  have w535042 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have w939379 : 0 ≤ sc.e * sc.T := by positivity
  have w305320 : w530770 (J.Y X) (w851296 w.A.tow058570 X) ≤ w604244 sc.n a + 100 * sc.e * sc.T := by
    linarith only [w418967, w399197, w728137, w987993.2, w190548, w957859, w535042, w939379]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 X) →
      dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) ≤ sc.e) →
      dist (w.A.w420401 P (J.Y X)) (w.A.w420401 P (w851296 w.A.tow058570 X)) ≤ sc.e +
        √((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
          2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
          2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    obtain ⟨E, h1, hE⟩ := J.w331730 w hX hP hQ
    rw [w405871 P hX.1]
    have w206681 : w225675 (w851296 (w.A.res P) X) ^ 2 = Real.log q := by rw [w761826 hX.1, hH]
    have hnc : w225675 (w.v439092 P sc.n a E) ≤ w225675 (J.Y X) + sc.e := by
      have w631905 := dist_triangle (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) 0
      have w860464 : dist (w.v439092 P sc.n a E) (w.A.w420401 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
      have hr : w225675 (w.A.w420401 P (J.Y X)) = w225675 (J.Y X) := v746865.w466093 P _
      have hc0 : w225675 (w.v439092 P sc.n a E) = dist (w.v439092 P sc.n a E) 0 := rfl
      have hr0 : w225675 (w.A.w420401 P (J.Y X)) = dist (w.A.w420401 P (J.Y X)) 0 := rfl
      linarith
    have hc0 := w603083 (w.v439092 P sc.n a E)
    have w987993 := abs_le.mp hE
    rw [w044525] at w987993
    have w502324 : dist (w.v439092 P sc.n a E) (w851296 (w.A.res P) X) ^ 2 ≤
        (w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
          2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [v758105, w206681]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) w502324⟩
    calc dist (w.A.w420401 P (J.Y X)) (w851296 (w.A.res P) X)
        ≤ dist (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n a E) + dist (w.v439092 P sc.n a E) (w851296 (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le w502324)
  have hM := v052466.w953472.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have w221876 := (hcone P hP hQ).2
  have w775326 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact w142431
  have hFa := w443747 w hX.1 w941848 he w689903 w775326
  rw [hsq] at hFa
  have w112085 := J.approx X hX
  have w513716 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have w892825 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have w468737 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have w531659 := w060139 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT w743664 he he1 sc.w659948 w513716 w892825
    (by positivity) w468737 rfl rfl
  have w010421 := (by linarith only [w531659, w490110] : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [w513716, w689903]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [w689903, w743664, hT]
  have w871604 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [w513716, w743664, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.w083655 w112085 hFa he hS1 hS2 hK0 sc.ω hM w010421
  have w376869 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have w496678 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  rw [w376869, w392273] at key
  have w344415 := Real.sq_sqrt w221876
  have hs0 := Real.sqrt_nonneg ((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
    2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have w491647 : (w225675 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, w689903]) 2
  have w347995 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have w616095 : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have w860464 : 2 * √sc.T + 1 ≤ sc.T := by linarith only [w729097, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul w860464 h2' (by positivity) w404670.le
      _ = 1 := by field_simp
  have w004267 : (w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have w349205 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [w349205]
    linarith only [w491647, w347995, w190548, w616095, w142431, w646646, w729097, hT]
  have w874173 : √((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt w004267
  have w354342 : (sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have w088121 : √((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = w225675 (J.Y X) ^ 2 + 2 * (w225675 (J.Y X) * sc.e) + sc.e * sc.e + Real.log q -
      2 * w604244 sc.n a + 2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [w344415]; ring
  have hb1 : w225675 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((w225675 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * w604244 sc.n a +
      2 * ((w225675 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right w874173 he.le
  have w604278 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have w807491 : w604244 sc.n a - 100 * sc.e * sc.T ≤ w530770 (J.Y X) (w851296 w.A.tow058570 X) := by
    linarith only [key, w354342, w088121, hb1, hb2, w604278, w957859, w535042, w190548, w939379]
  rw [abs_le]
  constructor
  · linarith only [w807491]
  · linarith only [w305320]

end w883580
