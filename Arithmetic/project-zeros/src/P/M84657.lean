module
public import P.M14122
public import P.M88318
public import P.M92873

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

namespace w956602

theorem w728114 {c c' ce : ℕ} {B x h : ℝ} {s : w816080} (hs : w218267 c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (w951511 : s.T * h⁻¹ ≤ s.τ) :
    w864537 ce c' B x (s.w116905 (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have w857782 : (1 : ℝ) ≤ s.T := by linarith [s.w487912]
  have w417284 : (1 : ℝ) ≤ s.G := by linarith [s.w487912, s.w935568]
  have w646872 : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh w857782
  have w236722 : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ w857782 hcc
  have w735590 : 0 < s.T ^ c' := by positivity
  exact
    { w487912 := (pow_le_pow_right₀ hx hcc).trans hs.w487912
      w804391 := hs.w804391
      w669941 := hs.w669941
      w712866 := w236722.trans hs.w712866
      w406919 := (pow_le_pow_right₀ w646872 hcc).trans hs.w406919
      w659948 := (pow_le_pow_right₀ w646872 hcc).trans hs.w659948
      w537392 := hs.w537392
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ w735590 w236722
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      w272391 := hs.w272391
      w771002 := hs.w771002
      w919198 := (pow_le_pow_right₀ w646872 hcc).trans hs.w919198
      w445622 := (pow_le_pow_right₀ w417284 hcc).trans hs.w445622
      w314360 := rfl
      w849148 := w951511 }

end w956602

theorem w075200 (hH : w416668) : ∃ w833587 : ℕ, ∀ ce : ℕ, w833587 ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (w930378 w879939 K : ℕ), w879939 ≤ ce → ∀ (ϑ h₀ a w243174 : ℝ), 0 < ϑ → (K * w879939 + 1 : ℝ) ≤ h₀ →
    ∀ w430135 : ℕ, c₁ * (ce + w930378 + w879939 + cS + K + ⌈a⌉₊ + ⌈w243174⌉₊ + ⌈h₀⌉₊ + 1) ≤ w430135 →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc : w816080) (h : ℝ), v232698 w430135 B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : w816080, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ w648824.w841544 sc' ∧
      (∀ c : ℕ, c ≤ w930378 → w864537 ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ w430135 ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ w879939 → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ w243174 →
        w579524 c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      w695342 w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), w849085 n p → ∀ J : w.w514595 sc q p,
        ∃ J' : w.w514595 sc' q p, J'.Y = J.Y := by
  obtain ⟨w634582, hS⟩ := w918270 hH
  refine ⟨max w634582 20, fun ce hce => ?_⟩
  have w658196 : w634582 ≤ ce := le_trans (le_max_left _ _) hce
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, w234599⟩ := hS ce w658196
  refine ⟨cS, 2000, fun w930378 w879939 K w613851 ϑ h₀ a w243174 w370961 hh₀ w430135 w645461 B => ?_⟩
  obtain ⟨w769879, w208193⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have w968460 : 0 < w769879 := by rw [w208193]; exact lt_min w370961 (by norm_num)
  have w961587 : w769879 ≤ ϑ := by rw [w208193]; exact min_le_left _ _
  have w429957 : w769879 ≤ 1 / 20 := by rw [w208193]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ w769879 := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop w968460).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ w769879) := by gcongr
      _ = x ^ w769879 := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η w387727 w527486 n hn1 hn2 w sc h hs k₀ hk₀ w324407 => ?_⟩
  obtain ⟨w447473, w790218⟩ := hx₀ x hx
  have w584357 : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => w447473
  have w002394 : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) w447473
  clear w447473
  have hx1 : 1 ≤ x := le_trans (by norm_num) w002394
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, w430135 = c0 + 1 := ⟨w430135 - 1, by omega⟩
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : 0 < sc.T := by linarith
  have w254762 : x ^ (c0 + 1) ≤ sc.T := hs.w487912
  have w766997 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans w254762
  have w888314 : x ≤ sc.T := by simpa using w766997 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) w254762 (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.w712866
  have w646872 : sc.T ≤ h := le_trans (le_self_pow₀ w857782 (by omega)) hh
  have w420040 : 1 ≤ h := le_trans w857782 w646872
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) w387727
  have w565863 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) w458178.le
  have w066083 : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans w324407
  have w603626 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have w125032 : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have w962787 : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left w125032 (le_trans zero_le_one w420040)
    linarith
  have w660085 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left w603626 (le_trans zero_le_one w420040)
    linarith
  have w639435 : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have w143865 : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast w143865
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have h1 := sc.ω.w654244
    rw [w713276, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have w134757 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.w899016 P hP
  have w006016 := (sc.w694196 P hP).1
  have w768970 := (sc.w694196 P hP).2
  have w180309 : (7 : ℝ) ≤ sc.Y := by linarith
  have w352372 : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) w420040
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le w420040 w857782) (by omega)
    linarith [hs.w406919]
  have w692140 : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have w948685 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log w735590 (by linarith)
  have w922451 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w841241 : Real.log sc.Y ≤ x ^ w769879 := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) w922451
    linarith [hs.w771002]
  have w014510 : x ^ w769879 ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 w961587) hn1
  have w067174 : Real.log sc.Y ≤ n := le_trans w841241 w014510
  have w147913 : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ w769879 :=
      mul_le_mul hn2 w841241 w692140.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ w769879 ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at w429957 ⊢; linarith)
    have w170980 : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.v113546 hx1 w962787 w660085 n w143865 hnle
  have h0 : 0 < ((sc.w436387 n w143865 hnle).w920846.T ^ ce)⁻¹ := inv_pos.2 (pow_pos w735590 _)
  have h1 : ((sc.w436387 n w143865 hnle).w920846.T ^ ce)⁻¹ ≤ 1 / (sc.w436387 n w143865 hnle).w920846.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ w735590 (le_self_pow₀ w857782 (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.w174030.trans (inv_anti₀ (pow_pos w735590 _) (pow_le_pow_right₀ w857782 (by omega)))
  have h2 : (sc.w436387 n w143865 hnle).w920846.τ ≤
      (((sc.w436387 n w143865 hnle).w920846.T ^ ce)⁻¹ / (sc.w436387 n w143865 hnle).w920846.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.w840497
    have w551961 := sc.w282656
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.w126749.le w735590.le) (div_le_div_of_nonneg_right hee w735590.le) 4
    linarith
  have h3 : ((sc.w436387 n w143865 hnle).w920846.G / ((sc.w436387 n w143865 hnle).w920846.T ^ ce)⁻¹) ^ 20 ≤
      (sc.w436387 n w143865 hnle).w920846.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have w232560 : sc.T ≤ sc.G := sc.w935568
    have w417284 : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ w417284 (by omega)
      _ ≤ sc.ω.Λ := hs.w445622
  have hE : ∀ c : ℕ, c ≤ c0 → w864537 ce c B x ((sc.w436387 n w143865 hnle).w920846.w116905 _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => w956602.w728114 hD hx1 hc w639435 h0 h1 h2 h3 (hs.w704563 w962787)
  have w282965 : w648824.w841544 ((sc.w436387 n w143865 hnle).w920846.w116905 _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (w584357 ()) w888314, w147913, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg w735590.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w219738)
  refine ⟨(sc.w436387 n w143865 hnle).w920846.w116905 _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, w282965,
    fun c hc => hE c (by omega), w254762, w692140, w948685, hs.w771002, ?_, ?_, ?_⟩
  · intro c hc Θ w650868 w155282 M hM
    have w131366 := hE c (by omega)
    have w257762 : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ w258206 (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) w650868
    have w511562 : 0 < Θ := by linarith
    have w377698 : ((K * w879939 : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have w468835 : K * w879939 ≤ ⌈h₀⌉₊ := by
      have : ((K * w879939 : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * w879939 := Nat.mul_le_mul_left K hc
    have w714966 : K * c ≤ c0 + 1 := by omega
    have w983960 : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * w879939 : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { w350050 := w282965
        w174030 := ?_
        w669941 := w131366.w669941
        w406919 := w131366.w406919
        w659948 := w131366.w659948
        w537392 := w131366.w537392
        thin := w131366.thin
        w272391 := w131366.w272391
        w919198 := w131366.w919198
        w412723 := ?_
        w935568 := w131366.w712866
        w219237 := ?_
        w890138 := w458178
        w551512 := ?_
        w943696 := ?_
        w767261 := ?_
        w848283 := ?_
        w835297 := ?_
        w694232 := w131366.w445622 }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos w735590 _) (pow_le_pow_right₀ w857782 (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ w511562.le w155282 c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := w766997 _ w714966
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr w243174 ?_)
      have h1 : w243174 ≤ ⌈w243174⌉₊ := Nat.le_ceil w243174
      have h2 : ((1000 * ⌈w243174⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈w243174⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := w527486
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos w511562 w155282 (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left w067174 (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ w258206 (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have w158765 : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at w158765
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) w254762 (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := w387727
  · intro m hm lo U hlo hU
    have w233753 := hE cS (by omega)
    have w942395 : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * w879939 := by positivity
      linarith
    have w103363 : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := w527486
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) w002394
    have w262360 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have w831488 : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ w355499 η := Int.ceil_nonneg (div_nonneg w262360.le w458178.le)
    have w827890 : (w355499 η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have w680143 : (w355499 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right w827890.le w458178.le
      rw [add_mul, div_mul_cancel₀ _ w458178.ne', one_mul] at this
      exact this
    have w142167 : Real.exp ((w355499 η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((w355499 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have w607876 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) w387727
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have w738511 : (w355499 η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := w766997 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 w458178.le) w831488
      linarith
    refine w234599 cS le_rfl B x w _ _ η m 0 (w355499 η) lo U w233753 w282965 w458178 w103363 hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using w142167
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact w857782
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.w669941
    · show Real.exp ((w355499 η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact w738511
  · intro q _ p hp J
    obtain ⟨w585370, hJ1⟩ := J.w819275 w n w143865 hnlt hp (by linarith)
    obtain ⟨w153466, hJ2⟩ := w178017.w514595.v746314 w w585370 (sc' := (sc.w436387 n w143865 hnle).w920846.w116905 _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl w585370.hat
    exact ⟨w153466, hJ2.trans hJ1⟩

end w920300.w665743
