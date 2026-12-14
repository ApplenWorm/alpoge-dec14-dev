module
public import P.M25131
public import P.M83406
public import P.M90104
public import P.M18767
public import P.M01379
public import P.M11731

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace w508407
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w796285 {k : ℕ} (R : Fin k → ℕ) : Fintype.card (w982506.w775258 R) = 2 * ∑ v, R v := by
  simp [w982506.w775258, Fintype.card_sigma, Finset.mul_sum]

theorem w716618 {w809109 d H : ℝ} (w916902 : 1 ≤ w809109) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (w809109 * (2 * H) ^ (e - 1)) + 3 * w894435 (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log w809109 + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have w664756 : 2 ≤ 2 * H * n := by nlinarith
  have w099661 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) w664756
  have w437587 : 0 ≤ Λ := w667311.le.trans w099661
  have w326091 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have w262404 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  have w690953 : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log w809109 / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg w262404 w667311.le
  have w055743 : 0 ≤ b := div_nonneg w690953 w667311.le
  have hca : Real.log w809109 = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have w481434 : Real.log w809109 ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left w099661 ha0
  have w495113 : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left w099661 w055743
  have hsplit : (80 + 20 * (Real.log w809109 + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have w502370 : Real.log (w809109 * (2 * H) ^ (e - 1)) = Real.log w809109 + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have w689903 : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have w857782 : Real.log (w809109 * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [w502370]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul w689903 hlH w326091 (by positivity)
    linarith
  have w829658 : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have w137266 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have w944431 : w894435 (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold w894435
    exact mul_le_mul w829658 hlm (Real.log_nonneg (by linarith)) (by positivity)
  have w828013 : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have w599381 : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul w828013 w495113 w690953 (by positivity)
    linarith
  have w902941 : ((2 * n : ℕ) : ℝ) * Real.log (w809109 * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left w857782 (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have w631112 : 0 ≤ a * Λ := mul_nonneg ha0 w437587
  have w946843 : 0 ≤ b * Λ := mul_nonneg w055743 w437587
  have w456038 : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn w631112
  have w475049 : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn w946843
  have w303567 : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn w437587
  have w824431 : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have w353047 : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have w629055 : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have w838305 : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have w862646 : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have w023185 : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at w902941
  rw [w862646] at w599381
  rw [w023185]
  have w870312 : 3 * w894435 (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← w838305]; linarith
  linarith

theorem w470306 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.w555175 k) (s : Finset (v921748 L)) (x : v921748 L → ℝ),
    (∀ p ∈ s, ∃ E' : w904492.v999155 (h.A.res p.1.P).M k, E.w540751 p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e))) →
    ∑ p ∈ s, x p * h.w866283 p ≤
      2 * E.w492462 * (∑ v, h.v319926 (E.z v) + c * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
  classical
  obtain ⟨w809109, w916902, hN⟩ := w233020.w067184 h
  have w110546 : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log w809109 + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, w605702⟩ := w816423.w591650 h E
  set c := 80 + 20 * (Real.log w809109 + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.w492462), ∀ g : v921748 L → ℝ,
      (∀ p ∈ s, ∃ E' : w904492.v999155 (h.A.res p.1.P).M k, E.w540751 p E' ∧
        g p = w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) →
      ∑ p ∈ s, g p * h.w866283 p ≤ ∑ v, h.v319926 (E.z v) + c * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
    intro e he g hg
    obtain ⟨he1, w441559⟩ := Finset.mem_Icc.1 he
    have w194282 := hN (w793363 E.w858857 E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (w706600 E.w858857 E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ w809109 * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le w916902 (one_le_pow₀ (by linarith))
    have hm := h.w937453 (w982506.lam E.z E.R) hW (w793363 E.w858857 E.R e) hN1 w194282
      (s.image fun p => p.1.P)
    rw [w796285, Fintype.card_fin] at hm
    have w592248 := w716618 (d := (Fintype.card h.D : ℝ)) w916902 w110546 hH (n := E.w492462) he1 w441559
    set T := s.image fun p : v921748 L => p.1.P with hT
    have w423081 : ∑ p ∈ s, g p * h.w866283 p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : v921748 L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.w866283, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (w153484.w520933 h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.w884184 P (w982506.v388986 (v675756 h.ω (w793363 E.w858857 E.R e)))
            (v747052.Sub.w530411 ⊤ (h.e (w982506.w775258 E.R) (w982506.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.w884184 P (w982506.v388986 (v675756 h.ω (w793363 E.w858857 E.R e)))
            (v747052.Sub.w530411 ⊤ (h.e (w982506.w775258 E.R) (w982506.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have w181890 : E.w492462 = ∑ v, E.R v := rfl
    rw [← w181890] at hm
    rw [w423081]
    linarith
  set g : ℕ → v921748 L → ℝ := fun e p =>
    if hp : p ∈ s then w322504.w553964 ((hx p hp).choose.w915440 e) - w322504.w553964 (E.w915440 e) else 0 with w697879
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = w322504.w553964 ((hx p hp).choose.w915440 e) - w322504.w553964 (E.w915440 e) := by
    intro e p hp
    simp [w697879, hp]
  calc ∑ p ∈ s, x p * h.w866283 p = ∑ e ∈ Finset.Icc 1 (2 * E.w492462), ∑ p ∈ s, g e p * h.w866283 p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.w492462),
          (∑ v, h.v319926 (E.z v) + c * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.w492462 * (∑ v, h.v319926 (E.z v) + c * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end w508407

end w883580.Field
