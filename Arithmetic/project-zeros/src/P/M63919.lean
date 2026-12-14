module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M67785
public import P.M63204
public import P.M18884
public import P.M88786
public import P.M33401
public import P.M48861
public import P.M44968
public import P.M38826
public import P.M37323
public import P.M24752
public import P.M17583
public import P.M03106
public import P.M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w949905

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem w267362 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * (T ^ 4)⁻¹) :
    w176568 x T ≤ 3 / T := by
  have w404670 : 0 < T := by linarith
  have w216720 : 4 * (T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 4]
  have hb := w116633 h0 (hx.trans w216720)
  have hsx : √x ≤ 2 / T ^ 2 := by
    calc √x ≤ √(4 * (T ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = 2 / T ^ 2 := by
        rw [show 4 * (T ^ 4)⁻¹ = (2 / T ^ 2) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (by positivity)
  have w254762 : x * T ≤ 3 / T ^ 2 := by
    calc x * T ≤ 4 * (T ^ 4)⁻¹ * T := mul_le_mul_of_nonneg_right hx w404670.le
      _ = 4 / T ^ 3 := by field_simp
      _ ≤ 3 / T ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos w404670 2]
  unfold w176568
  calc √(Real.binEntropy x + x * T) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 6 / T ^ 2 + 3 / T ^ 2 := by field_simp; ring
        rw [this]
        have : 3 * √x ≤ 6 / T ^ 2 := by
          calc 3 * √x ≤ 3 * (2 / T ^ 2) := by gcongr
            _ = 6 / T ^ 2 := by ring
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

private theorem w966962 {τ S T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 2 * (T ^ 3)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ T) : w001460 τ S ≤ 3 / T := by
  have w404670 : 0 < T := by linarith
  have w341115 : τ ^ ((3 : ℝ) / 4) ≤ 2 / T ^ 2 := by
    have hp : (τ ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = τ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have w363802 : τ ^ (3 : ℕ) ≤ (2 / T ^ 2) ^ (4 : ℕ) := by
      calc τ ^ (3 : ℕ) ≤ (2 * (T ^ 3)⁻¹) ^ (3 : ℕ) := pow_le_pow_left₀ h0 hτ 3
        _ = 8 / T ^ 9 := by field_simp; ring
        _ ≤ 16 / T ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) < T ^ 8 := by positivity
          nlinarith
        _ = (2 / T ^ 2) ^ (4 : ℕ) := by field_simp; ring
    rw [← hp] at w363802
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 w363802
  have w438600 : τ * S ≤ 2 / T ^ 2 := by
    calc τ * S ≤ 2 * (T ^ 3)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = 2 / T ^ 2 := by field_simp
  unfold w001460
  calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 9 / T ^ 2 := by ring
        rw [this]
        have : (0:ℝ) ≤ 1 / T ^ 2 := by positivity
        have w734877 : 3 * (2 / T ^ 2) + 2 / T ^ 2 = 8 / T ^ 2 := by ring
        have w089285 : 8 / T ^ 2 ≤ 9 / T ^ 2 := by gcongr; norm_num
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

theorem w319290 (hT : w841544 sc) {M : ℝ} (w646646 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) {τ S : ℝ}
    (w551961 : 0 ≤ τ) (hτ : τ ≤ 2 * M * (sc.T ^ 4)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    M * (70 * sc.e + 40 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) +
      2 * (M * (50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) + M * sc.T ^ (-10 : ℝ) +
      100 * M * √sc.T * w001460 τ S ≤ v670591 sc 1 * √M := by
  set T := sc.T with w954161
  have w879478 : 100 ≤ T := sc.w487912
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have he0 := sc.w126749
  have he1 : sc.e ≤ 1 / T := sc.w174030
  have w013769 := sc.w282656
  have w925897 : sc.τ ≤ (T ^ 4)⁻¹ / 2 := by
    have h1 : sc.e ≤ 1 / 100 := he1.trans (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
    have h4 : sc.e ^ 4 ≤ 1 / 2 := by
      have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le h1 4
      linarith [show ((1:ℝ) / 100) ^ 4 ≤ 1 / 2 by norm_num]
    calc sc.τ ≤ (sc.e / T) ^ 4 := sc.w840497
      _ = sc.e ^ 4 * (T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ 1 / 2 * (T ^ 4)⁻¹ := by gcongr
      _ = (T ^ 4)⁻¹ / 2 := by ring
  have w957931 : (T ^ 10)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have w203289 : w176568 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 3 / T :=
    w267362 w879478 (by positivity) (by linarith)
  have w392273 : w176568 (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 3 / T :=
    w267362 w879478 (by positivity) (by linarith)
  have w982111 : T ^ (-10 : ℝ) ≤ 1 / T := by
    calc T ^ (-10 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have w463283 : M ≤ T := hM.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T)
  have w363802 : τ ≤ 2 * (T ^ 3)⁻¹ := by
    calc τ ≤ 2 * M * (T ^ 4)⁻¹ := hτ
      _ ≤ 2 * T * (T ^ 4)⁻¹ := by gcongr
      _ = 2 * (T ^ 3)⁻¹ := by field_simp
  have hK : w001460 τ S ≤ 3 / T := w966962 w879478 w551961 w363802 hS0 hS
  set r := √T with w350856
  have hr0 : 0 < r := Real.sqrt_pos.2 w404670
  have w227885 : r * r = T := Real.mul_self_sqrt w404670.le
  have hr1 : 1 ≤ r := by
    rw [w350856, show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt w857782
  have hsum : M * (70 * sc.e + 40 * w176568 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) +
      2 * (M * (50 * sc.e + 4 * w176568 (2 * (T ^ 4)⁻¹ + sc.τ) T)) + M * T ^ (-10 : ℝ) +
      100 * M * r * w001460 τ S ≤ 615 * M / r := by
    have a1 : M * (70 * sc.e + 40 * w176568 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) ≤ M * (190 / T) := by
      apply mul_le_mul_of_nonneg_left _ w646646
      have : 70 * sc.e ≤ 70 / T := by
        calc 70 * sc.e ≤ 70 * (1 / T) := by gcongr
          _ = 70 / T := by ring
      have : 40 * w176568 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 120 / T := by
        calc 40 * w176568 (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 40 * (3 / T) := by gcongr
          _ = 120 / T := by ring
      have : (190 : ℝ) / T = 70 / T + 120 / T := by ring
      linarith
    have a2 : 2 * (M * (50 * sc.e + 4 * w176568 (2 * (T ^ 4)⁻¹ + sc.τ) T)) ≤ M * (124 / T) := by
      have : 50 * sc.e + 4 * w176568 (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 62 / T := by
        have w747348 : 50 * sc.e ≤ 50 * (1 / T) := by gcongr
        have w583709 : 4 * w176568 (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 4 * (3 / T) := by gcongr
        have : (62 : ℝ) / T = 50 * (1 / T) + 4 * (3 / T) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left this w646646
      have e : M * (124 / T) = 2 * (M * (62 / T)) := by ring
      linarith
    have a3 : M * T ^ (-10 : ℝ) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left w982111 w646646
    have w560602 : 100 * M * r * w001460 τ S ≤ 100 * M * r * (3 / T) := by
      apply mul_le_mul_of_nonneg_left hK; positivity
    have hT' : T = r * r := w227885.symm
    have c1 : M * (190 / T) + M * (124 / T) + M * (1 / T) = 315 * M / r * (1 / r) := by
      rw [hT']; field_simp; ring
    have c2 : 100 * M * r * (3 / T) = 300 * M / r := by rw [hT']; field_simp; ring
    have w915672 : 315 * M / r * (1 / r) ≤ 315 * M / r := by
      have : 0 ≤ 315 * M / r := by positivity
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      nlinarith
    have w905775 : (615 : ℝ) * M / r = 315 * M / r + 300 * M / r := by ring
    linarith
  refine hsum.trans ?_
  have hm0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hm : √M ≤ T ^ (1 / 2000 : ℝ) := by
    calc √M ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  have w937804 : (615 : ℝ) ≤ T ^ (997 / 6000 : ℝ) := by
    have w619423 : (615 : ℝ) ^ 7 ≤ T := by
      have w739633 : (615 : ℝ) ^ 7 ≤ 10 ^ 20 := by norm_num
      have w676482 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact w739633.trans (w676482.trans hT.1)
    calc (615 : ℝ) = ((615 : ℝ) ^ 7) ^ ((7 : ℕ)⁻¹ : ℝ) := by
          rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ T ^ ((7 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) w619423 (by positivity)
      _ ≤ T ^ (997 / 6000 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w036682 : 615 * √M ≤ T ^ (-(1 / 3) : ℝ) * r := by
    have hr' : r = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have w306891 : T ^ (-(1 / 3) : ℝ) * r = T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by
      rw [hr', ← Real.rpow_add w404670, ← Real.rpow_add w404670]; norm_num
    rw [w306891]
    calc 615 * √M ≤ 615 * T ^ (1 / 2000 : ℝ) := by gcongr
      _ = T ^ (1 / 2000 : ℝ) * 615 := by ring
      _ ≤ T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by gcongr
  have w032394 : v670591 sc 1 = T ^ (-(1 / 3) : ℝ) := by
    unfold v670591; rw [pow_one]
  rw [w032394]
  have w426712 : M = √M * √M := (Real.mul_self_sqrt w646646).symm
  calc 615 * M / r = (615 * √M) * √M / r := by rw [mul_assoc 615 (√M) (√M), ← w426712]
    _ ≤ (T ^ (-(1 / 3) : ℝ) * r) * √M / r := by gcongr
    _ = T ^ (-(1 / 3) : ℝ) * √M := by field_simp




private theorem w145079 {A : v746865} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w457906 {A : v746865} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w145079 _ _ _

private theorem w722919 {m : ℕ} (X X' : w131897 → ZMod m) :
    v780494 (fun ω => w136914 X ω ≠ w136914 X' ω) ≤ v780494 (fun ω => X ω ≠ X' ω) :=
  w357961.w080701.v724198.w344807 fun ω h heq => h (by unfold w136914; rw [heq])

private theorem w999256 (hT : w841544 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) (hS : 0 ≤ S) :
    20 * sc.e + 20 * w176568 (2 * τ + 2 * sc.τ) sc.T ≤ sc.T ^ (-10 : ℝ) + 100 * √sc.T * w001460 τ S := by
  have w910656 : (1000 : ℝ) ≤ sc.T := le_trans (by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w957931 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  set u : ℝ := (sc.T ^ 10)⁻¹ with w428303
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [w428303, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu : sc.T ^ (-10 : ℝ) = u := by
    rw [Real.rpow_neg w404670.le]; norm_cast
  have he : sc.e ≤ u ^ 2 := by
    have h := hT.2.2
    rw [Real.rpow_neg w404670.le] at h
    have : sc.T ^ (20 : ℝ) = (sc.T ^ 10) ^ 2 := by
      rw [← pow_mul]; norm_cast
    rw [this, ← inv_pow] at h
    exact h
  have he0 : 0 < sc.e := sc.w126749
  have hs0 : 0 < sc.τ := sc.w282656
  have w671154 : sc.τ ≤ sc.e ^ 4 := by
    refine sc.w840497.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    exact div_le_self he0.le (by linarith)
  have w941848 : sc.τ * sc.T ≤ sc.e ^ 4 := by
    have h1 := sc.w840497
    have h2 : (sc.e / sc.T) ^ 4 * sc.T ≤ sc.e ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : sc.T ≤ sc.T ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [pow_pos he0 4]
    nlinarith
  have w336326 : 0 ≤ 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by positivity
  rw [hu]
  by_cases w925897 : τ ≤ sc.τ
  · have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hx : 2 * τ + 2 * sc.τ ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith
    have w927355 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx12 : 2 * τ + 2 * sc.τ ≤ 1 / 2 := by nlinarith [pow_pos hu0 2]
    have hb := w883580.w116633             hx0 hx12
    have hsq : √(2 * τ + 2 * sc.τ) ≤ 2 * u ^ 4 := by
      rw [show 2 * u ^ 4 = √((2 * u ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have w254762 : (2 * τ + 2 * sc.τ) * sc.T ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith [mul_le_mul_of_nonneg_right w925897 w404670.le]
    have hf : w176568 (2 * τ + 2 * sc.τ) sc.T ≤ u / 40 := by
      unfold w176568
      rw [show u / 40 = √((u / 40) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have h4 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h42 : u ^ 4 ≤ u ^ 2 / 16000 := by
        have : u ^ 2 ≤ 1 / 16000 := by nlinarith
        nlinarith [pow_pos hu0 2]
      nlinarith
    have hk : 0 ≤ 100 * √sc.T * w001460 τ S := by unfold w001460; positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hu0.le]
  · replace w925897 := not_le.1 w925897
    have w546120 : 0 < τ := lt_trans hs0 w925897
    have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have w501123 : 2 * τ + 2 * sc.τ ≤ 4 * τ := by linarith
    have hx1 : 2 * τ + 2 * sc.τ ≤ 1 := by linarith
    have hb := w883580.w423174 hx0 hx1
    have hr1 : (2 * τ + 2 * sc.τ) ^ ((3 : ℝ) / 4) ≤ 4 * τ ^ ((3 : ℝ) / 4) := by
      refine (Real.rpow_le_rpow hx0 w501123 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      simpa using this
    have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge w546120 (by linarith : τ ≤ 1) (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
      simpa using this
    have hf : w176568 (2 * τ + 2 * sc.τ) sc.T ≤ 5 * √sc.T * w001460 τ S := by
      unfold w176568 w001460
      have heq : √(25 * sc.T * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) =
          5 * √sc.T * √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← heq]
      refine Real.sqrt_le_sqrt ?_
      have hrp : 0 ≤ τ ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr w404670.le, mul_nonneg h0 hS, mul_nonneg w404670.le (mul_nonneg h0 hS)]
    have w531252 : 20 * sc.e ≤ u := by nlinarith
    linarith

theorem w947750 (hT : w841544 sc) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w869645 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.w514595 sc (Q₀ α) (a α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) :
    v974137 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) S (100 * Fintype.card σ * √sc.T)
      (Fintype.card σ * sc.T ^ (-10 : ℝ)) := by
  intro X X' hX hX' τ w551961 hτ1 hpr
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have w646646 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w941848 : 1 ≤ √sc.T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt w857782
  have w532320 : 0 ≤ w001460 τ S := Real.sqrt_nonneg _
  have w337249 : 0 ≤ sc.T ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have w046396 : dist ((w889322.v361912 fun α => (J₀ α).tow223076.tow889322).Y X)
      ((w889322.v361912 fun α => (J₀ α).tow223076.tow889322).Y X') ≤
      ∑ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) :=
    w457906 _ _ _
  by_cases hτ : τ ≤ 1 / 4
  · obtain ⟨w815779, -⟩ := (w834876 (E := fun α ω => X ω α)).1 hX
    obtain ⟨w244651, -⟩ := (w834876 (E := fun α ω => X' ω α)).1 hX'
    have w443008 : ∀ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) ≤
        20 * sc.e + 20 * w176568 (2 * τ + 2 * sc.τ) sc.T := fun α =>
      w178017.w514595.w979577 w (J₀ α) (J₀ α) (w815779 α) (w244651 α) hτ
        ((w722919 _ _).trans ((w357961.w080701.v724198.w344807 fun ω h heq => h (congrFun heq α)).trans hpr))
    calc _ ≤ _ := w046396
      _ ≤ ∑ _α : σ, (20 * sc.e + 20 * w176568 (2 * τ + 2 * sc.τ) sc.T) := Finset.sum_le_sum fun α _ => w443008 α
      _ = Fintype.card σ * (20 * sc.e + 20 * w176568 (2 * τ + 2 * sc.τ) sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) + 100 * √sc.T * w001460 τ S) :=
        mul_le_mul_of_nonneg_left (w999256 hT w551961 hτ hS0) w646646
      _ = _ := by ring
  · replace hτ := not_le.1 hτ
    by_cases hM : Fintype.card σ = 0
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hM
      refine w046396.trans ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      have w245098 := w992261 hT hσ w869645 J₀ hS X X' hX hX' τ w551961 hτ1 hpr
      have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < τ) hτ1
          (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
        simpa using this
      have hk : 1 / 2 ≤ w001460 τ S := by
        unfold w001460
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg w551961 hS0])
      have he1 : v670591 sc 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
      have he0 : 0 ≤ v670591 sc 1 := Real.rpow_nonneg (by linarith) _
      have w630804 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ := by
        rw [Real.sqrt_le_left w646646]; nlinarith
      have w631381 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
      refine w245098.trans ?_
      have h1 : v670591 sc 1 * √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (mul_le_of_le_one_left w631381 he1).trans w630804
      nlinarith [mul_le_mul_of_nonneg_left w941848 (mul_nonneg w646646 w532320), mul_nonneg w646646 w337249]


end w920300.w949905
