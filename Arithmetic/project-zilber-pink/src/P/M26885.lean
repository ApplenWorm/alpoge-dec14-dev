module

public import P.M38826

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

theorem w066774 (w : w178017) (sc : w816080) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α)) (X : ∀ α, w131897 → ZMod (q α))
    (hX : w369767 fun ω α => X α ω) : w225675 (w.v377735 J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact w305512 _
  have h0 : w381257 Finset.univ (fun _ : σ => (0 : w.A.M.F)) = 0 := by
    unfold w381257
    exact hz _
  have hU : ∀ α, w369767 (X α) := fun α => ((w834876.mp hX).1 α)
  have hlip := w121177 Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.A.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ => w178017.w514595.w847700 w (J α) (hU α)
  calc w225675 (w.v377735 J X) = dist (w381257 Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w517461 {T N k z ε β ζ w282358 δ : ℝ} (hT : 100 ≤ T) (w578897 : 1 ≤ k) (hk : k ≤ T)
    (w333658 : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N) (hβ : N ≤ β)
    (w396909 : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ w282358) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * (ε * √k) * (10 * min w282358 (β * T) * √(k * z)) +
        (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * min w282358 (β * T) * √(k * z)) ≤
      N * k * (β / T + 100 * ε * w282358 * √z) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w532320 : 0 ≤ k := by linarith
  have w102513 : 1 ≤ T ^ 9 := one_le_pow₀ w857782
  have hN1 : 1 ≤ N := le_trans w102513 hN
  have w595136 : 0 < N := by linarith
  have w814361 : 0 < β := by linarith
  have w813904 : 0 ≤ β * T := by positivity
  set m := min w282358 (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 w813904
  have hm1 : m ≤ w282358 := min_le_left _ _
  have w304552 : m ≤ β * T := min_le_right _ _
  have w668099 : √(k * z) = √k * √z := Real.sqrt_mul w532320 z
  have w914312 : √k * √k = k := Real.mul_self_sqrt w532320
  have w064034 : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq w404670.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz w333658 w404670.le
      _ = T ^ 2 := by ring
  have w354554 : √N * √N = N := Real.mul_self_sqrt w595136.le
  have w800707 : 0 ≤ √N := Real.sqrt_nonneg N
  have w515400 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have w851424 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := w354554
  have w234203 : 0 ≤ √T := Real.sqrt_nonneg T
  have w809678 : 0 ≤ √z := Real.sqrt_nonneg z
  have w959327 : 0 ≤ √k := Real.sqrt_nonneg k
  have w563508 : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have w754179 : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have w747106 : 0 ≤ 10 * m * √(k * z) := by positivity
  have w414016 : 10000 ≤ T ^ 2 := by nlinarith
  have w619423 : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) w595136.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt w404670.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have w911673 : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * w282358 * √z := by
    rw [w668099]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, w914312]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * w282358 * √z := by
    rw [w668099]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, w914312]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have w777486 : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [w354554]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hD : 16 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have w798747 : 0 < T ^ 5 := by positivity
    have e1 : 16 * N ^ 2 * (1 / (N * T ^ 5)) = 16 * N / T ^ 5 := by field_simp <;> ring
    rw [e1]
    have h3 : 16 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 16 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left w754179 (by positivity)
    have h4 : 16 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ w798747 (by positivity)]
      have w602379 : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) w578897
      have w944431 : 640 ≤ k * T ^ 2 := by linarith
      have w285842 : 0 ≤ N * β * T ^ 3 := by positivity
      calc 16 * N * (10 * (β * T) * T) * (4 * T) = 640 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right w944431 w285842
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      √N * (ε * √k) * (10 * m * √(k * z)) + √N * ζ * (10 * m * √(k * z)) +
        16 * N ^ 2 * δ * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp <;> ring
  have hrhs : N * k * (β / T + 100 * ε * w282358 * √z) = N * k * β / T + 100 * N * k * ε * w282358 * √z := by
    ring
  have w739633 : 0 ≤ 10 * N * k * ε * w282358 * √z := by positivity
  rw [hrhs]
  linarith

theorem w293290 {N R T β G k ε δ : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T)
    (w465659 : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (R + 2)) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * (ε * √k) + 4 * N * δ ≤ 2 * (ε + 1 / T) * √(k * N) := by
  have w404670 : 0 < T := by linarith
  have w595136 : 0 < N := by linarith
  have w221876 : 0 < R := by linarith
  have hx1 : 1 ≤ N * R * T := by
    have : 1 * 1 * 1 ≤ N * R * T := by gcongr; linarith
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS : N * (R + 2) ≤ 3 * (N * R) := by nlinarith
  have hS0 : 0 < N * (R + 2) := by positivity
  have w522544 : 0 < δ := by rw [hδ]; positivity
  have w815846 : N * R * T ≤ (N * R * T) ^ 12 := le_self_pow₀ hx1 (by norm_num)
  have w502249 : 2 * (N * (R + 2)) / δ = 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have w463900 : Real.log (2 * (N * (R + 2)) / δ) ≤ 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [w502249]
    have hpos : 0 < 2 * (N * (R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have w072677 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤
      36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by
    have hc : 0 ≤ N * 2000 * (N * (R + 2)) := by positivity
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)
        ≤ N * 2000 * (N * (R + 2)) * (2 * (N * (R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left w463900 hc
      _ = 4000 * N ^ 2 * T ^ 5 * (N * (R + 2)) ^ 2 := by ring
      _ ≤ 4000 * N ^ 2 * T ^ 5 * (3 * (N * R)) ^ 2 := by gcongr
      _ = 36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by ring
  have w619423 : 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ (N * R * T) ^ 12 := by
    have w880662 : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have w043364 : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have w122025 : 36000 ≤ T ^ 7 := by
      have : (100 : ℝ) ^ 7 ≤ T ^ 7 := by gcongr
      norm_num at this ⊢; linarith
    have w751008 : N ^ 4 * R ^ 2 * T ^ 5 ≤ N ^ 12 * R ^ 12 * T ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul w880662 w043364 (by positivity) (by positivity)) (by positivity)
    calc 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ T ^ 7 * (N ^ 4 * R ^ 2 * T ^ 5) :=
          mul_le_mul_of_nonneg_right w122025 (by positivity)
      _ ≤ T ^ 7 * (N ^ 12 * R ^ 12 * T ^ 5) := mul_le_mul_of_nonneg_left w751008 (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) w465659)]
    exact w465659
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨?_, le_trans w072677 w619423, le_trans w072677 (le_trans w619423 hxL), ?_⟩
  · nlinarith
  ·
    have w532320 : 0 ≤ k := by linarith
    have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul w532320]
    have w202417 : 1 ≤ √(k * N) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      apply Real.sqrt_le_sqrt
      nlinarith
    have h4 : 4 * N * δ = 4 / T ^ 5 := by rw [hδ]; field_simp
    have w798747 : 4 / T ^ 5 ≤ 2 / T := by
      rw [div_le_div_iff₀ (by positivity) w404670]
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      nlinarith
    have w791868 : 2 / T ≤ 2 * (1 / T) * √(k * N) := by
      have : 0 ≤ 2 * (1 / T) := by positivity
      calc 2 / T = 2 * (1 / T) * 1 := by ring
        _ ≤ 2 * (1 / T) * √(k * N) := by gcongr
    have w951981 : ε * √(k * N) ≤ 2 * ε * √(k * N) := by
      have : 0 ≤ ε * √(k * N) := by positivity
      linarith
    calc √N * (ε * √k) + 4 * N * δ = ε * (√N * √k) + 4 * N * δ := by ring
      _ = ε * √(k * N) + 4 / T ^ 5 := by rw [hsq, h4]
      _ ≤ 2 * ε * √(k * N) + 2 * (1 / T) * √(k * N) := by linarith
      _ = 2 * (ε + 1 / T) * √(k * N) := by ring

end w883580
