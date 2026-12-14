module

public import P.M97925
public import P.M92805
public import P.M87997
public import P.M68878
public import P.M49501
public import P.M92873
public import P.M49191
public import P.M59431

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w334975 (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def v888293 (w₀ : w178017 L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (w494630 w₀ ϖ) 4) + 1

theorem w411873.w438292 {c c' : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : v232698 c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : v232698 c' B x sc h := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hs.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have w236722 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
  have w593036 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) w236722
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.w487912, hs.n_eq, hs.w174030.trans hinv, hs.w669941, hs.w422166,
    w236722.trans hs.w712866, w593036.trans hs.w406919, w593036.trans hs.w659948, hs.w537392, fun P hP => ?_, hs.w272391,
    hs.w771002, w593036.trans hs.w919198, (pow_le_pow_right₀ w417284 hc).trans hs.w445622⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem w411873.w541605 {c w430135 : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hs : v232698 c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (w430135 + 2) ≤ c) : ∃ sc' : w816080, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (w430135 + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      v232698 w430135 B x sc' h := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have h0 : 0 < (sc.T ^ (w430135 + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (w430135 + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ w404670 (le_self_pow₀ w857782 (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (w430135 + 1))⁻¹ :=
    hs.w174030.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (w430135 + 1))⁻¹ / sc.T) ^ 4 :=
    sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) (div_le_div_of_nonneg_right hee w404670.le) 4)
  have h3 : (sc.G / (sc.T ^ (w430135 + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (w430135 + 1)) ^ 20 ≤ (sc.G * sc.G ^ (w430135 + 1)) ^ 20 := by
          gcongr; exact sc.w935568
      _ = sc.G ^ (20 * (w430135 + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ w417284 hc
      _ ≤ sc.ω.Λ := hs.w445622
  refine ⟨sc.w116905 _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (w411873.w438292 hs hx (by omega)).w116905 _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (Nat.le_succ _))

theorem w411873.w889026 (w₀ : w178017 L) (ϖ : 𝓞 L) : 0 ≤ w494630 w₀ ϖ := by
  unfold w494630
  split_ifs with hϖ
  · exact (Classical.choose_spec (w415031 w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem w334235 (w₀ : w178017 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (w925635 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (w183792 : β₀ ≤ 1 / 100) :
    ∀ A a aQ w437575 : ℝ, 0 ≤ A → ∃ c₀ : ℝ, w437575 ≤ c₀ ∧ 0 < c₀ ∧ ∀ w430135 : ℕ, ∃ c : ℕ, w430135 ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, w699599 β₀ η n (f t)) →
    ∀ w : w178017 L, w.tov166225 = w₀.tov166225 → ∀ (sc : w816080) (h : ℝ), w108486 w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : w816080) (_ : NeZero (w678359 q (w334975 A x) (x ^ c₀) m)),
      w131981 w sc h n N M f β₀ η q (w334975 A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ v918804 (x ^ c₀) ∧
      v232698 w430135 B x sc' h ∧
      x ^ 2 ≤ Real.log (w678359 q (w334975 A x) (x ^ c₀) m) ∧ Real.log (w678359 q (w334975 A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (w678359 q (w334975 A x) (x ^ c₀) m) ≤ Real.log q + v888293 w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.v886128.w514595 sc' (w678359 q (w334975 A x) (x ^ c₀) m)
        (w189047.w321324 (w189047.w225257 fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (v153280 n + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n)),
        w369767 (fun o i => E i o) →
          w225675 (w855193 w P sc.n (fun β i => w226739 N n M • w305071 (n := n) f h η (v153280 n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ w437575 hA
  have w144644 : 0 ≤ w494630 w₀ ϖ := w411873.w889026 w₀ ϖ
  obtain ⟨c₀, w103583, hc₀, hc⟩ := w411873.w849280 A a aQ w437575 (max (w915061 w₀ ϖ) (w494630 w₀ ϖ))
    (w494630 w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA w144644
  refine ⟨c₀, w103583, hc₀, fun w430135 => ?_⟩
  obtain ⟨w175595, w513829⟩ := w411873.w064032
  obtain ⟨c, w645461, w277847, w589096, w394284, w524411, hx⟩ := hc w430135 w175595
  refine ⟨c, w645461, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η w387727 w527486 n hn1 hnx N M f hN hM w589469 w054873 w hw sc h hs q _ w094685 w423175 => ?_⟩
  have K : w411873.w626514 A a aQ c₀ c w430135 w175595 B (max (w915061 w₀ ϖ) (w494630 w₀ ϖ)) (w494630 w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (w334975 A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have w246520 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have w593152 : x ^ c ≤ sc.T := hs.w487912
  have w254762 : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans w593152
  have w646872 : sc.T ^ c ≤ h := hs.w712866
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w646872
  have w767044 : (0 : ℝ) < h := by linarith
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w593036 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ w306346 (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.w406919
  have w438916 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w404670.le w420040
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.w694196 P₀ hP₀).1.trans (sc.w694196 P₀ hP₀).2)
  have w597482 : 0 < sc.Y := by linarith
  have w108215 : Real.log sc.Y ≤ B * Real.log x := hs.w771002
  have w311977 : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) w593036
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := w108215
  have w758091 := Real.log_mul w767044.ne' w404670.ne'
  have w662980 := Real.log_nonneg w857782
  have w045678 := Real.log_nonneg w420040
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have w180663 : Real.log sc.T ≤ B * Real.log x := by linarith
  have w191897 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.w537392]; exact_mod_cast (hs.thin P hP).1
  have w768970 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.w694196 P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [w191897 P hP, w593036, hlo, w438916]
  have w107586 : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have w817533 : x ^ (0.9 : ℝ) ≤ x := by linarith [K.w324921, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have w410042 : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans w817533).trans (Nat.le_ceil x)
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w387727
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have w409383 : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := w593152
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using w409383 1 (by push_cast; linarith)
  have w557845 : (x ^ c₀) ^ 14 ≤ sc.T := w409383 14 (by push_cast; linarith)
  have w264161 : (x ^ c₀) ^ 20 ≤ sc.T := w409383 20 (by push_cast; linarith)
  have w646482 : (x ^ c₀) ^ 50 ≤ h := (w409383 50 (by push_cast; linarith)).trans (w236722.trans w646872)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.w174030.trans (inv_anti₀ w404670 w236722)
  have w110354 : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) w557845)
  have w568438 : sc.τ ≤ v918804 (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have w939379 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le w404670.le
    have w462221 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]; linarith [sc.w174030, div_le_one_of_le₀ w857782 w404670.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one w939379 w462221 (by norm_num)
      _ ≤ sc.e := div_le_self sc.w126749.le w857782
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) w264161)
  have w755319 : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have w502788 : h ≤ h ^ 2 := by nlinarith
  have w707638 : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    w646482.trans (w502788.trans (le_mul_of_one_le_right (by positivity) w755319))
  have w817782 : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.w858311 _ hlh; push_cast; linarith
  have w528228 : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le w254762 k
    have w654377 : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ w420040 (by omega))
        (hxk.trans (pow_le_pow_right₀ w857782 (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) w654377 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 w524411
      _ ≤ sc.ω.Λ := hs.w659948
  have w798550 : w.w809109 ≤ sc.T := by
    by_cases w916902 : w.w809109 ≤ 1
    · linarith
    · push_neg at w916902
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ w916902.le (by norm_num : (10 : ℕ) ≠ 0), hs.w490487]
  have w497236 : h / (w226739 N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (w226739 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt w589469).trans K.w276691) w767044.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right w502788 (by positivity)
  set m : ℝ := max (w494630 w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (w494630 w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have w161653 : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have w570558 : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI w449987 : NeZero (w678359 q (w334975 A x) (x ^ c₀) m) :=
    ⟨by unfold w678359 w589752; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ w161653.ne')) w570558.ne') w570558.ne'⟩
  have w949643 : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast w161653
  have w331746 : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast w570558
  have hq3 : Real.log (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (w334975 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold w678359 w589752
    push_cast
    rw [Real.log_mul (by positivity) w331746.ne', Real.log_mul (by positivity) w331746.ne',
      Real.log_mul w190203.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have w742603 : 0 ≤ 2 * (w334975 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have w245098 := K.mod n hn1 hnx (Real.log q) w423175
  have w715069 : Real.log (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact w245098.1
  have w907063 : (0 : ℝ) < (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have w828219 : Real.log q ≤ Real.log (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', w399353, hn', hT', w681963, hτ', hG', w888618, hY', w034466⟩ :=
    w411873.w541605 hs.tov232698 hx1 w589096
  have w730263 : ((w519940 β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold w519940
    have w087017 : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) w387727
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have w157047 : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) w458178.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.w158275
    linarith
  have w166180 : sc.Y ^ sc.n * (h * sc.T ^ (w430135 + 1)) ^ w175595 ≤ (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) w907063, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul w767044.ne' (by positivity), Real.log_pow]
    have := K.w515110 _ _ _ w108215 hlh w180663 sc.n w107586
    push_cast
    linarith
  have w221290 : (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (w678359 q (w334975 A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (w678359 q (w334975 A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log w907063).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.w862646])
  have w365556 := w513829 (M := M) w430135 c w277847 w589096 w.v886128 hs.tov232698 w399353 hn' hT' w681963 hτ' hG' w888618 hY' f hβ₀ w183792 w458178
    (w527486.trans K.w859977) w730263 w054873 w410042 (w678359 q (w334975 A x) (x ^ c₀) m) w166180 w221290
  have w685318 : w875043 sc.ω sc.n n f β₀ h η :=
    ⟨w767044, w458178, sc.w098468, w410042, w054873, w183792, w420040, fun P hP => by
      linarith [w191897 P hP, w593036, hlo, w438916, w879478, mul_le_mul_of_nonneg_left w879478 w767044.le]⟩
  have hD : Fintype.card w.tov166225.D = Fintype.card w₀.tov166225.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', w449987,
    ?_, le_rfl, w646482, w399353, hn', hT' ▸ hST, ?_, hτ' ▸ w568438, w034466,
    w094685.trans w828219, w715069, ?_, w365556, K.w049471, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (w628075 w sc f β₀ h η w685318 hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.w304326, w707638, w817782, w528228⟩, hs.w294370.2.1, hs.w490487.trans K.w730150⟩
        ST := hST
        w560378 := w110354
        w934701 := w568438
        w926837 := w798550
        w247121 := w685318
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans w646482
        hG := w497236
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) w589469
        w332101 := K.w332101
        w762454 := Nat.le_add_left _ _
        w963530 := w527486.trans K.w963530
        w641148 := fun P hP => by
          have w134757 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
          have w464893 : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (w768970 P hP)).trans w108215
          have := K.w641148 _ w464893 sc.n w107586
          rw [← Real.log_le_log_iff (by positivity) w190203, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        w493516 := fun P hP => by
          show (Fintype.card w.tov166225.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left w715069 (Nat.cast_nonneg _)).trans K.w104601
        w425097 := fun P hP => by
          refine ⟨K.w632472.trans (hPx P hP).le, ?_⟩
          have w502008 : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.w324921, hnx]
          exact_mod_cast w502008
        w403858 := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w144644 (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := w925635 }
  · rw [w681963, inv_pow]
    exact inv_anti₀ (by positivity) (w557845.trans (le_self_pow₀ w857782 (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold v888293; linarith [w245098.2]

end w920300.v493898
