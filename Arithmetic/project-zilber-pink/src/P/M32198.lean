module
public import P.M52190
import P.M45505
import P.M24752
import P.M02033
import P.M59124
import P.M12812
import P.M01786
import P.M38826
import P.M15707
import P.M17583
import P.M15800
import P.M89966
import P.M60849
import P.M10489
import P.M82334
import P.M18643

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w799527 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : Fin 2 → X) :
    w381257 Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold w381257
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w360789]
  have w713276 : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [w661912]

theorem w178017.w514595.v101106 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.w514595 sc q a) : ∃ J' : w.w514595 sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : w131897 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem w320612 (cH cF m c : ℕ) (w358442 : m = 20 * cF + 60)
    (w839225 : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : w816080) (g : w566519) (w080981 : w111917 c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (w785716 : v298554 g L) (iA w563421 : ℕ) (hK : g.K ≤ 2 * L)
    (w218792 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (w467514 : L ≤ iA) (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K)
    (w911764 : ∀ i, iA ≤ i → i < w563421 → w785716.w785716 i = 1) (w703557 : ∀ i, w563421 ≤ i → w785716.w785716 i = 0) (w492879 : w785716.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : w785716.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (w231921 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (w881811 : k * Real.log q₀ ≤ z) (w650175 : z ≤ sc.T)
    (w255117 w875734 : ℕ) [NeZero w255117] [NeZero w875734] (w004919 : w255117 = (q₀ : ℕ) ^ (n' + b)) (w713750 : w875734 = (q₀ : ℕ) ^ k)
    (w046396 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ w875734) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((w875734 : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log w875734 ≤ sc.T) ∧
    ((0 : ℝ) < w875734) ∧
    ((w875734 : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ w875734) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.v820467 ⌊sc.lo⌋₊ ζ) ∧
    (w849085 1 (g.w771401 iA w563421)) ∧
    (g.w616240 (g.w771401 iA w563421)) ∧
    (∀ m μ, g.w771401 iA w563421 m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((w255117 : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ w255117) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with w954161
  set w766643 : ℝ := (T ^ m)⁻¹ with w845982
  set w132257 : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with w941003
  have w611030 := w080981
  obtain ⟨⟨he, w607208⟩, w040200, w491383, w874779, w209457, w600442, w895748, w223238, w594193⟩ := w611030
  have w879478 : (100 : ℝ) ≤ T := sc.w487912
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w814361 : 0 < g.β := g.w751549
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [w839225]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have w462188 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have w009657 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (w462188 ha)
  have w171211 : m ≤ c := w009657 (by omega)
  have w951089 : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (w462188 (by omega))
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w018205 : T ≤ g.β * T := le_mul_of_one_le_left w404670.le w195375
  have w162731 : g.β ≤ g.β * T := le_mul_of_one_le_right w814361.le w857782
  have w313674 : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ w857782 h
  have w710346 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have w772611 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (w313674 h).trans w874779
  have w726002 : sc.lo ≤ sc.Y := sc.w498222
  have w302801 : Real.log sc.Y ≤ T := sc.w041072
  have w331395 : Real.log g.β ≤ T := w610878 hc1 w080981
  have he0 : 0 < sc.e := sc.w126749
  have w232560 : T ≤ sc.G := sc.w935568
  have hm1 : 1 ≤ m := by omega
  have w154262 : 60 ≤ m := by omega
  have w118301 : 20 * cF + 60 ≤ m := by omega
  have w610325 : 0 < w766643 := by simp only [w845982]; positivity
  have hTm : T ≤ T ^ m := by simpa using w313674 hm1
  have hee : sc.e ≤ w766643 := he.trans (by simp only [w845982]; exact inv_anti₀ (by positivity) (w313674 w171211))
  have w157757 : T ≤ w132257 := le_max_of_le_left w232560
  have w236921 : (1 : ℝ) ≤ w132257 := le_trans w857782 w157757
  have w180309 : (7 : ℝ) ≤ sc.Y := sc.w581903
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith
  have w517172 : (sc.n : ℝ) ≤ T := sc.w971371
  have w720189 : (w875734 : ℝ) = (q₀ : ℝ) ^ k := by rw [w713750]; push_cast; ring
  have w533376 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have w169950 : Real.log w875734 ≤ T := by
    rw [w720189, Real.log_pow]
    exact w881811.trans w650175
  have w998529 : (0 : ℝ) < w875734 := by rw [w720189]; positivity
  have w527008 : (w875734 : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log w998529]; exact Real.exp_le_exp.mpr w169950
  have w515559 : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ w722820 sc.w098468
  have w976234 : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ w875734 := by
    intro a ha
    refine le_trans ?_ w046396
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      w710346 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul w515559 h1 (by positivity) (by positivity)
  have w828013 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) w879478 3
  have w619423 : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C w070888 hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans w828013) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := w313674 w070888
  have w371824 : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x w070888 hC w819175 hx0 hx
    have h1 := w619423 w070888 hC
    have w337249 : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ w337249.ne'
  have hTY : T ≤ sc.Y := w018205.trans ((by simpa using w710346 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (w209457.trans w726002))
  have w903276 : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le w404670).mpr w491383
  have w140591 : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (w903276.trans (Real.log_le_log w404670 hTY)) (by positivity)
      _ ≤ T := sc.w746105
  have w856389 : (g.K : ℝ) * g.η ≤ T := w903276.trans ((Real.log_le_sub_one_of_pos w404670).trans (by linarith only [w404670]))
  have w357378 : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by omega)) (by positivity)
  have w193382 : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ w404670.le w018205 m
  have w629962 : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) w357378 cH
  have w231626 : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [w845982, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have w238147 : m + 22 ≤ c := w009657 (by omega)
  have w353897 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ w857782
  have w911018 : (T ^ 22 * (w132257 * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [w941003, max_eq_right h]
      have w598639 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ w404670.le w018205 22
      have w354342 : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := w462188 (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := w710346 w354342
        _ ≤ sc.ω.Λ := w600442
    · rw [w941003, max_eq_left h]
      have w736210 : 0 ≤ sc.G := by linarith only [w232560, w857782]
      have w251178 : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (w313674 w238147))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left w251178 w736210
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.w659948
  have w391168 : (w132257 * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ w911018
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) w353897) 20
  have w673009 : g.β⁻¹ ≤ (w766643 / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := w772611 (w009657 (by omega))
    have w908112 : (w766643 / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [w845982]; field_simp; ring
    rw [w908112]; exact inv_anti₀ (by positivity) h
  have w402105 : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact w772611 w951089
  have w797696 : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := w710346 w951089
  have w332920 : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.v820467 ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(w223238 P hP).1, (w223238 P hP).2.trans ?_⟩
    gcongr
  have w442258 : w849085 1 (g.w771401 iA w563421) := by
    rw [← g.w858808 htA]
    refine v088177.w984150 (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < w563421 then 1 else 0) ≤ 1
    split_ifs <;> simp
  have w935266 : g.w616240 (g.w771401 iA w563421) := by rw [← g.w858808 htA]; exact v088177.w744601 _
  have w010422 : ∀ m μ, g.w771401 iA w563421 m μ ≤ 1 := by rw [← g.w858808 htA]; exact v088177.w269961 _
  have w684889 : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using w710346 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [w879478]) w814361.le
      _ ≤ (g.β * T) ^ c := h1
  have w155335 : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using w313674 hc1
    linarith only [h1, w879478]
  have w782974 : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left w684889 (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := w231921
  have w383551 : (w255117 : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [w004919]; push_cast; ring
  have w021397 : 10 * g.β * sc.Y ≤ w255117 := by
    rw [w383551]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ w533376
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := w782974
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * w766643 with w681963
  set G' : ℝ := 10 ^ 6 * T ^ 20 * w132257 with hG'
  have w787238 : T ≤ T ^ 20 := by simpa using w313674 (show 1 ≤ 20 by norm_num)
  have w496135 : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * w132257 := by
      calc (1 : ℝ) ≤ w132257 := w236921
        _ ≤ 10 ^ 6 * w132257 := le_mul_of_one_le_left (by linarith only [w236921]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * w132257) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have w164678 : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := w313674 (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [w879478]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have w506224 : e' ≤ 1 / T ^ 20 := by
    rw [w681963, w845982, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [w164678]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := w772611 (w009657 (by omega))
    have h4 : (w766643 / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [w845982]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (w766643 / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [w681963]; linarith only [w610325]
  have w827815 : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ w911018
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', w681963, w845982, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [w879478]
    calc 10 ^ 6 * T ^ 20 * w132257 ≤ 120 * T ^ 2 * T ^ 20 * w132257 := by gcongr
      _ = T ^ 22 * (w132257 * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨w879478, w857782, w404670, w814361, hce, hc1, w462188, w009657, w171211, w951089, w195375, hX1, w018205, w162731, w313674, w710346, w772611, w726002,
    w302801, w331395, he0, w232560, hm1, w154262, w118301, w610325, hTm, hee, w157757, w236921, w180309, w722820, w517172, w720189, w533376, w169950, w998529,
    w527008, w515559, w976234, w828013, w619423, w371824, hTY, w903276, w140591, w856389, w357378, w193382, w629962, w231626, w238147, w353897, w911018,
    w391168, w673009, w402105, w797696, w332920, w442258, w935266, w010422, w684889, w155335, w782974, w383551, w021397, w787238, w496135,
    w164678, w506224, hτ', w827815⟩

end w883580
