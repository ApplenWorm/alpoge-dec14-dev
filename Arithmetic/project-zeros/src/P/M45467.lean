module

public import P.M20223
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M54238
public import P.M88318
public import P.M48249
public import P.M65327
public import P.M23067
public import P.M59365
public import P.M84438

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

open w920300.v599355.w134335.w873966

set_option maxHeartbeats 800000 in
theorem w234658 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → sc.n = n → v274379 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → w875043 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * w330231 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w996456 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : v568754 w sc h η (fun α => w189047.w225257 (w154837 f α)) (fun _ : w761229 m r Λ ⊕ w908730 m r Λ => 2 ^ side)
        (w330231 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + w648824.v670591 sc 5),
      w648824.w974681 sc (fun α => (w189047.w225257 (w154837 f α)).w321324 h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + w648824.v670591 sc 5) := by
  obtain ⟨w833587, w007134⟩ := w502244.w918270 hH
  refine ⟨max w833587 20, fun ce hce => ?_⟩
  obtain ⟨cS, w234599⟩ := w007134 ce (le_trans (le_max_left _ _) hce)
  clear w007134
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have w672386 : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have w338353 : cS ≤ c := le_trans (le_max_left _ _) hc
  have w982931 : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) w672386
  have w678454 : 3000 ≤ c := le_trans (Nat.le_add_right _ _) w672386
  clear hc w672386
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ w978939 _hn w878374 w686733 hrm w016178 w449542 hfm hN w690640
    he₀ w910240 w270924 w449610 w800076 hD hρ hε0 w184709 w647291 w062476 hδ w721042 w315701 w656390
  obtain ⟨S, hA⟩ := w656390
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w180663 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hΘ : (100 : ℝ) ≤ Θ := w878374.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 : Θ ^ c ≤ sc.T := w878374.pow_le
  have w671688 : Θ ≤ sc.T := (le_self_pow₀ w650868 (ne_of_gt (lt_of_lt_of_le (by norm_num) w678454))).trans w731313
  have w245485 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 (le_trans (by norm_num) w678454)).trans w731313
  have w648977 : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ w650868 hk)).trans w731313
  have w102513 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (w648977 5 (le_trans (by norm_num) w678454))
  have w787238 : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (w648977 5 (le_trans (by norm_num) w678454))
  have w017283 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := w648977 2500 (le_trans (by norm_num) w678454)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ w857782 (le_trans (by norm_num) w678454)).trans w978939.w712866
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ w650868) hN
  have w256883 : (N : ℝ) ≤ sc.T := by
    refine w690640.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w629137 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, w573712⟩ := w073230 (K := 30 + 20000 * (cS + 30)) hΘ w731313 w982931 (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear w982931
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' w573712
  have hu1 : (1 : ℝ) ≤ u := w650868.trans w573712
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w154330 : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow w404670]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have w000959 : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := w878374.w370372
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left w154330 (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at w721042
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at w315701
    linarith
  have w889606 : w648824.w841544 sc := by
    unfold w648824.w841544
    refine ⟨w017283, ?_, ?_⟩
    · rw [hu2]
      linarith [w981415, w573712, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [w978939.w314360]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg w404670.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w219738)
  clear w017283
  have hSup := w234599 c w338353 B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) w978939 w889606 w878374.w910063
    (by linarith [w878374.w536597]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact w857782)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact w978939.w669941)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact w857782)
    (by simp only [sub_self, Int.cast_zero]; exact w404670.le) (Nat.zero_le _) le_rfl le_rfl
  clear w234599
  have w579418 : ∀ b : Λ, w323308 m f (w683684 hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [w323308, w189047.w225257, w928885, w683684, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have w034648 : ∀ b : Λ, (w323308 m f (w683684 hrm (Sum.inr b))).v364617 0 0 0 := by
    intro b
    rw [w579418 b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := w132360 (Λ := Λ) hrm
  have w453616 : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have w039680 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have w181839 : (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have w502249 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) ≤ 4 := by
    rw [w039680, w181839, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have w356182 : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [w502249]⟩
  have w539995 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), w039680, w181839]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := w878374.names
  have w234552 : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have w221876 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left w234552 (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have w795835 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ w857782
  have w886785 : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 w102513)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ w420040 (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w657881 : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le w420040 w795835
  have w080981 : v477383.w142918 (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, w102513, ?_, ?_, le_rfl, by rw [div_le_one w404670]; exact w857782, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ w857782 (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le w886785 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 (le_trans (by norm_num) w678454)
        _ ≤ sc.ω.Λ := w978939.w659948
  have w157654 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have w754179 : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans w245485
    exact w221876.trans w754179
  have w922757 : (w330231 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (w330231 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have w348618 : (w330231 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ w857782 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have w128125 : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 w886785
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [w878374.hT]
    have w004267 : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.w487912) w404670.le]
    have w595136 : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ w595136]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) w256883 (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have w190203 : ∀ b : Λ, w674901 m (fun s => if s = 0 then e₀ else side) (w683684 hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [w674901, w683684]
  have w142431 : ∀ b : Λ,
      Real.log (w674901 m (fun s => if s = 0 then e₀ else side) (w683684 hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [w190203 b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast w878374.w917391
  have w295099 : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg w629137 w180663]) (by linarith [mul_nonneg w629137 w180663])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (w674901 m (fun s => if s = 0 then e₀ else side) (w683684 hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    w502244.w135850 (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.w487912
      (by linarith [w142431 b, hW, mul_nonneg w629137 w180663]) w295099
  choose Q₀ w307765 hQq w328297 w127002 using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(w307765 b).ne'⟩
  have J₀ : ∀ b : Λ, w.w514595 sc (Q₀ b) (w971719 h η m f (w683684 hrm (Sum.inr b))) := fun b =>
    ((hSup _ (w034648 b)).1 (Q₀ b) ((le_max_right _ _).trans (w328297 b)) ((w127002 b).trans hUT)).some
  have hA' := w648824.w574675 (e := (w683684 hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (w328297 b), w127002 b⟩) J₀ hA
  rw [← w502244.w957029] at hA'
  have w032394 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  have w872062 : w648824.w974681 sc (fun i => w971719 h η m f (w683684 hrm (Sum.inl i))) (w502244.w505920 (w683684 hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + w648824.v670591 sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X w611673 => (hd A X w611673).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left w356182 hδ]
  have w775088 : v477383.v542217 (w502244.w505920 (w683684 hrm) S.y) (Θ ^ 2) ((w330231 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := w091555 w080981 w157654 w348618 (w272972 (w502244.w230651 (w683684 hrm)) S.rat)
    refine w975957 hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := w353451 w787238
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have w752278 : v477383.w623087 (w502244.w505920 (w683684 hrm) S.y) (w889322.v361912 fun a => (S.ζ (w683684 hrm (Sum.inl a))).tow889322)
      ((2 * ε + w648824.v670591 sc 5) * Real.sqrt (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ))) := by
    have hn := w623087.push (w623087.v663963 (w502244.w230651 (w683684 hrm)) S.w305471)
    intro X hX
    calc dist ((w502244.w505920 (w683684 hrm) S.y).Y X)
          ((w889322.v361912 fun a => (S.ζ (w683684 hrm (Sum.inl a))).tow889322).Y X)
        = dist ((w502244.w505920 (w683684 hrm) S.y).Y X)
          ((w502244.w505920 (w683684 hrm) (w889322.v361912 fun α => (S.ζ α).tow889322)).Y X) := by
          rw [w502244.w258465 (w683684 hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + w648824.v670591 sc 5) * Real.sqrt (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left w539995 hε0
          have h2 := mul_nonneg w032394 (Real.sqrt_nonneg (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) : ℝ))
          linarith
  let s' : v568754 w sc h η (fun a => w323308 m f (w683684 hrm (Sum.inl a)))
      (fun a => w674901 m (fun s => if s = 0 then e₀ else side) (w683684 hrm (Sum.inl a)))
      ((w330231 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + w648824.v670591 sc 5) :=
    ⟨fun a => S.ζ (w683684 hrm (Sum.inl a)), fun a => S.good (w683684 hrm (Sum.inl a)),
      w502244.w505920 (w683684 hrm) S.y, w775088, w752278⟩
  have hP : (fun a : w761229 m r Λ ⊕ w908730 m r Λ => w323308 m f (w683684 hrm (Sum.inl a))) =
      fun α => w189047.w225257 (w154837 f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : w761229 m r Λ ⊕ w908730 m r Λ =>
      w674901 m (fun s => if s = 0 then e₀ else side) (w683684 hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [w674901, w683684, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [w674901, w683684, h0]
  exact w020974 hP hq s' w872062

end w920300.v599355.w134335
