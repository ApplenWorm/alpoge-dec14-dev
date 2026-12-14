module
public import P.M30483
public import P.M89921
public import P.M26885

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w066774 (w : w178017 L) (sc : w816080) (β : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc β (q α) (a α))
    (X : ∀ α, w131897 → w778835 w.D (q α)) (hX : w369767 fun ω α => X α ω) :
    w225675 (w.v377735 J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.W.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact w305512 _
  have h0 : w381257 Finset.univ (fun _ : σ => (0 : w.W.M.F)) = 0 := by
    unfold w381257
    exact hz _
  have hU : ∀ α, w369767 (X α) := fun α => ((w834876.mp hX).1 α)
  have hlip := w121177 Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.W.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ =>
    w178017.w514595.w847700 w (J α) (hU α)
  calc w225675 (w.v377735 J X) = dist (w381257 Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w517461 {T N k z ε β ζ w282358 δ w809109 : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ w809109) (w251034 : w809109 ≤ T)
    (w578897 : 1 ≤ k) (hk : k ≤ T) (w333658 : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N)
    (hβ : N ≤ β) (w396909 : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ w282358) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * ((w809109 + 1) * (ε * √k) + δ) * (10 * min w282358 (β * T) * √(k * z)) +
        (√N * (ζ + ((w809109 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * min w282358 (β * T) * √(k * z)) ≤
      N * k * (β / T + 400 * w809109 * ε * w282358 * √z) := by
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
  have w522544 : 0 ≤ δ := by rw [hδ]; positivity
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
  have hNN : N ≤ N ^ 2 := by nlinarith
  have w006139 : (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) ≤
      34 * N ^ 2 * δ * (10 * m * √(k * z)) := by
    have h1 : N * δ + √N * δ + 32 * N ^ 2 * δ ≤ 34 * N ^ 2 * δ := by
      have a1 : N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right hNN w522544
      have a2 : √N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right (w851424.trans hNN) w522544
      linarith
    exact mul_le_mul_of_nonneg_right h1 w747106
  have hD : 34 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have w798747 : 0 < T ^ 5 := by positivity
    have e1 : 34 * N ^ 2 * (1 / (N * T ^ 5)) = 34 * N / T ^ 5 := by field_simp
    rw [e1]
    have h3 : 34 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 34 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left w754179 (by positivity)
    have h4 : 34 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ w798747 (by positivity)]
      have w602379 : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) w578897
      have w944431 : 1360 ≤ k * T ^ 2 := by linarith
      have w285842 : 0 ≤ N * β * T ^ 3 := by positivity
      calc 34 * N * (10 * (β * T) * T) * (4 * T) = 1360 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right w944431 w285842
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : N * k * β / (2 * T) + N * ((w809109 + 1) * (ε * √k) + δ) * (10 * m * √(k * z)) +
        (√N * (ζ + ((w809109 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      N * k * β / (2 * T) + (w809109 + 1) * (N * (ε * √k) * (10 * m * √(k * z))) +
        (w809109 + 1) * (√N * (ε * √k) * (10 * m * √(k * z))) + √N * ζ * (10 * m * √(k * z)) +
        (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hc0 : 0 ≤ w809109 + 1 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA hc0
  have hB' := mul_le_mul_of_nonneg_left hB hc0
  have w966046 : 0 ≤ 10 * N * k * ε * w282358 * √z := by positivity
  have w562137 : 2 * ((w809109 + 1) * (10 * N * k * ε * w282358 * √z)) ≤ 40 * w809109 * (10 * N * k * ε * w282358 * √z) := by
    have h2 : 2 * (w809109 + 1) ≤ 40 * w809109 := by linarith
    calc 2 * ((w809109 + 1) * (10 * N * k * ε * w282358 * √z)) = (2 * (w809109 + 1)) * (10 * N * k * ε * w282358 * √z) := by
          ring
      _ ≤ 40 * w809109 * (10 * N * k * ε * w282358 * √z) := mul_le_mul_of_nonneg_right h2 w966046
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp; ring
  have hrhs : N * k * (β / T + 400 * w809109 * ε * w282358 * √z) =
      N * k * β / T + 40 * w809109 * (10 * N * k * ε * w282358 * √z) := by ring
  rw [hrhs]
  linarith

theorem w293290 {N R T β G k ε δ w809109 : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T) (hc1 : 1 ≤ w809109)
    (w251034 : w809109 ≤ T) (w465659 : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (w809109 * R + 2)) ≤ (N * R * T) ^ 12 ∧
      2 * N * w809109 * (N * (w809109 * R + 2)) * Real.log (2 * (N * (w809109 * R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      2 * N * w809109 * (N * (w809109 * R + 2)) * Real.log (2 * (N * (w809109 * R + 2)) / δ) ≤
        (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * ((w809109 + 1) * (ε * √k) + δ) + 5 * N * δ ≤ 4 * w809109 * (ε + 1 / T) * √(k * N) := by
  have w404670 : 0 < T := by linarith
  have w595136 : 0 < N := by linarith
  have w221876 : 0 < R := by linarith
  have hc0 : 0 < w809109 := by linarith
  have hx1 : 100 ≤ N * R * T := by
    have : 1 * 1 * 100 ≤ N * R * T := by gcongr
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS0 : 0 < N * (w809109 * R + 2) := by positivity
  have hS : N * (w809109 * R + 2) ≤ 3 * (N * R * T) := by
    have h1 : w809109 * R ≤ T * R := mul_le_mul_of_nonneg_right w251034 w221876.le
    have h2 : 2 ≤ 2 * (R * T) := by nlinarith
    nlinarith
  have w522544 : 0 < δ := by rw [hδ]; positivity
  have w420780 : N * R * T ≤ (N * R * T) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
  have hrange : 2 * (N * (w809109 * R + 2)) ≤ (N * R * T) ^ 12 := by
    have e : (N * R * T) ^ 12 = (N * R * T) ^ 11 * (N * R * T) := by ring
    rw [e]
    have : 6 ≤ (N * R * T) ^ 11 := by linarith
    nlinarith
  have w502249 : 2 * (N * (w809109 * R + 2)) / δ = 2 * (N * (w809109 * R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have w463900 : Real.log (2 * (N * (w809109 * R + 2)) / δ) ≤ 2 * (N * (w809109 * R + 2)) * (N * T ^ 5) := by
    rw [w502249]
    have hpos : 0 < 2 * (N * (w809109 * R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have w072677 : 2 * N * w809109 * (N * (w809109 * R + 2)) * Real.log (2 * (N * (w809109 * R + 2)) / δ) ≤
      36 * (N ^ 4 * R ^ 2 * T ^ 8) := by
    have hc : 0 ≤ 2 * N * w809109 * (N * (w809109 * R + 2)) := by positivity
    calc 2 * N * w809109 * (N * (w809109 * R + 2)) * Real.log (2 * (N * (w809109 * R + 2)) / δ)
        ≤ 2 * N * w809109 * (N * (w809109 * R + 2)) * (2 * (N * (w809109 * R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left w463900 hc
      _ = 4 * N ^ 2 * T ^ 5 * w809109 * (N * (w809109 * R + 2)) ^ 2 := by ring
      _ ≤ 4 * N ^ 2 * T ^ 5 * T * (3 * (N * R * T)) ^ 2 := by gcongr
      _ = 36 * (N ^ 4 * R ^ 2 * T ^ 8) := by ring
  have w619423 : 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ (N * R * T) ^ 12 := by
    have w880662 : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have w043364 : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have w216720 : 36 ≤ T ^ 4 := by
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      norm_num at this ⊢; linarith
    have w751008 : N ^ 4 * R ^ 2 * T ^ 8 ≤ N ^ 12 * R ^ 12 * T ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul w880662 w043364 (by positivity) (by positivity)) (by positivity)
    calc 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ T ^ 4 * (N ^ 4 * R ^ 2 * T ^ 8) :=
          mul_le_mul_of_nonneg_right w216720 (by positivity)
      _ ≤ T ^ 4 * (N ^ 12 * R ^ 12 * T ^ 8) := mul_le_mul_of_nonneg_left w751008 (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) w465659)]
    exact w465659
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨hrange, le_trans w072677 w619423, le_trans w072677 (le_trans w619423 hxL), ?_⟩
  have w532320 : 0 ≤ k := by linarith
  have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul w532320]
  have w202417 : 1 ≤ √(k * N) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have w354554 : √N * √N = N := Real.mul_self_sqrt w595136.le
  have w515400 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN
  have w851424 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := w354554
  have w911673 : √N * δ + 5 * N * δ ≤ 6 * N * δ := by
    have := mul_le_mul_of_nonneg_right w851424 w522544.le
    linarith
  have w458281 : 6 * N * δ = 6 / T ^ 5 := by rw [hδ]; field_simp
  have w798747 : 6 / T ^ 5 ≤ 4 / T := by
    rw [div_le_div_iff₀ (by positivity) w404670]
    have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
    nlinarith
  have w144431 : 4 / T ≤ 4 * w809109 * (1 / T) * √(k * N) := by
    calc 4 / T = 4 * 1 * (1 / T) * 1 := by ring
      _ ≤ 4 * w809109 * (1 / T) * √(k * N) := by gcongr
  have w368922 : 0 ≤ ε * √(k * N) := by positivity
  have w951981 : (w809109 + 1) * (ε * √(k * N)) ≤ 4 * w809109 * (ε * √(k * N)) :=
    mul_le_mul_of_nonneg_right (by linarith) w368922
  calc √N * ((w809109 + 1) * (ε * √k) + δ) + 5 * N * δ
        = (w809109 + 1) * (ε * (√N * √k)) + (√N * δ + 5 * N * δ) := by ring
    _ ≤ (w809109 + 1) * (ε * √(k * N)) + 6 / T ^ 5 := by rw [hsq]; linarith
    _ ≤ 4 * w809109 * (ε * √(k * N)) + 4 * w809109 * (1 / T) * √(k * N) := by linarith
    _ = 4 * w809109 * (ε + 1 / T) * √(k * N) := by ring

end w883580.Field.v690086
