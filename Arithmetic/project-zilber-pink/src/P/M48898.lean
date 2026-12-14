module
public import P.M11466
public import P.M61922
public import P.M52545
public import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

theorem w560991 {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (w316566 : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have w941848 : 0 ≤ √T := Real.sqrt_nonneg T
  have w054511 : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have w857782 : 1 ≤ T + 1 := by linarith
  have w818485 : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have w690640 : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN w857782
  have w117650 : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ w818485]
    nlinarith
  have w453616 : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have w137482 : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have w551013 : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have w558977 : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have w128625 : (0 : ℝ) < N := by linarith
  have w043364 : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have w886785 : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left w043364 w128625.le
      _ = 22 * N * (T + 1) / ε := by ring
  have w871604 : 0 < N * (R + 2) := mul_pos w128625 (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have w823810 : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have w701380 : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ w818485.le
          nlinarith
  have w307765 : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have w182131 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left w886785 (by positivity)) w701380 w823810 (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) w871604.le) w823810
  have w707094 : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have w314142 : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have w218144 : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN w453616
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left w218144 (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left w707094 w128625.le
  have w145502 : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have w601221 : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem w153340 (w : w178017) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).w907786 n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → w131897 → Γ) (hY : w369767 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (w316566 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (w851296 w.A.tow058570 (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n v887503.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨w141772, w418712⟩ := w834876.mp hY
  have w820612 : ∀ j, Loc (Y j) := fun j => (w141772 j).1
  have w683326 : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (w141772 j).H
  have w757326 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have w941848 : 0 ≤ √T := Real.sqrt_nonneg T
  have w054511 : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with w726349
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have w995822 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [w726349, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.v090508 (w851296 w.A.tow058570 (Y j)) R B₀ ε := by
    intro j _
    refine w443747 w (w820612 j) w995822 hε w316566 ?_
    rw [w683326 j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (w851296 w.A.tow058570 (Y j)).v463997 = 0 :=
    fun j _ => (w.A.tow058570.w292090 (w437213 (w820612 j))).1
  obtain ⟨v, w910205, w624778, w220412⟩ := w858911 w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => w851296 w.A.tow058570 (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε w316566 hR1 rfl rfl
  let ν : v746865.v001272 w.A :=
    { supp := {ℓ}
      n := Function.update (fun w336998 => (w.A.pl w336998).v885041 0) ℓ n
      w907786 := by
        intro w336998
        by_cases h : w336998 = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl w336998).w453492 0 0).2.1 }
  have hbs : ∀ y, w228578 ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [w228578, ν]
  have w082701 : w606687 ν = Real.log ℓ * dist n v887503.o := by
    simp [w606687, ν]
  have w937869 : w.d.w664959 ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [v622112.w664959, ν]
  have h1 := w220412 ν
  rw [w937869, w082701] at h1
  simp only [hbs] at h1
  have hD := w.d.w285291 w910205.fin
  have w046396 : w381257 (Finset.univ : Finset (Fin N)) (fun j => w851296 w.A.tow058570 (Y j)) =
      w851296 w.A.tow058570 (fun ω j => Y j ω) := by
    rw [← w231015 w.A.tow058570 w418712 w820612]
    unfold w392675
    simp
  have hnb : w225675 (w381257 (Finset.univ : Finset (Fin N)) (fun j => w851296 w.A.tow058570 (Y j))) ≤ √(N * T) := by
    rw [w046396]
    have h2 := w761826 (W := w.A.tow058570) hY.1
    rw [w757326] at h2
    rw [← Real.sqrt_sq (w603083 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have w565682 : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [w565682] at h1 w624778
  have hdn : 0 ≤ dist n v887503.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n v887503.o := by
    have hv1 : w225675 v ≤ dist v (w381257 (Finset.univ : Finset (Fin N)) (fun j => w851296 w.A.tow058570 (Y j))) +
        w225675 (w381257 (Finset.univ : Finset (Fin N)) (fun j => w851296 w.A.tow058570 (Y j))) := by
      simp only [w903466.w225675]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ w225675 v.w219048 * dist n v887503.o := (w.A.pl ℓ).w459121 v n
      _ ≤ w225675 v * dist n v887503.o := mul_le_mul_of_nonneg_right (w560912.w257955 (w280452 w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n v887503.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (w851296 w.A.tow058570 (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have w788689 : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) w788689
  have w203211 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have w445726 : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set w508236 : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (w851296 w.A.tow058570 (Y j)) n with w773264
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (w851296 w.A.tow058570 (Y j)) n = Real.log ℓ * w508236 := by
    rw [w773264, Finset.mul_sum]
  have w836084 := mul_le_mul_of_nonneg_left hbv w445726.le
  have w424394 := mul_le_mul_of_nonneg_left hθs w445726.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n v887503.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * w508236 := w424394
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n v887503.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n v887503.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n v887503.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n v887503.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n v887503.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ w445726]
    nlinarith
  have hc := w560991 hN1 hT hε w316566
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, w726349, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, w726349, hT₀]
    exact hc.2
  have w157548 : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ w445726]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end w883580
