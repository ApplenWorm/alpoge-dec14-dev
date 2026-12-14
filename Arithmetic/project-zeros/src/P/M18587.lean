module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426
public import P.M58647
public import P.M17051
public import P.M84537
public import P.M27595
public import P.M69813
public import P.M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w920341 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) {c θ : ℝ≥0} (w703197 : c * θ ≤ 1) :
    (w503295 c (w134067 P θ)).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w503295, w134067]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [w503295, w134067]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans w703197
  · simp [w503295, w134067, h3 j k hj]
  · refine h4 j k fun h0 => w713276 ?_
    simp [w503295, w134067, h0]

theorem w347452 {w : w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, w889322 w (Γ α)) (X : w131897 → ∀ α, Γ α) :
    (w889322.smul c (w889322.v361912 F)).Y X = (w889322.v361912 fun α => w889322.smul c (F α)).Y X := by
  show c • w381257 Finset.univ (fun α => (F α).Y fun o => X o α) =
    w381257 Finset.univ fun α => c • (F α).Y fun o => X o α
  exact w883580.w024786 _ _ _

theorem w597817 {w : w178017} {Γ : Type} [Fintype Γ] {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w964559 {sc : w816080} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * w648824.v670591 sc 3 + 11 * w648824.v670591 sc 2 ≤ w648824.v670591 sc 9 := by
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : w648824.v670591 sc 2 ≤ w648824.v670591 sc 3 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) w404670.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : w648824.v670591 sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold w648824.v670591
    rw [← Real.rpow_add w404670]
    congr 1
    ring
  have w740289 : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg w404670.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)))
  have hpos : 0 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * w648824.v670591 sc 3 + 11 * w648824.v670591 sc 2 ≤ 21 * w648824.v670591 sc 3 := by linarith
    _ = w648824.v670591 sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold w648824.v670591
        ring
    _ ≤ w648824.v670591 sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = w648824.v670591 sc 9 := mul_one _

theorem w123772 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), w551197 w sc q ((w515581 r (g α.1) α.2).w321324 h η),
      (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 (w308241 q₁ Y.y) (w889322.v361912 fun α => (ζ α).tow889322)
          ((10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨w281512, hG⟩ := w594127.w016387.w825736 hH
  refine ⟨max w281512 20, fun ce hce => ?_⟩
  obtain ⟨cG, w344235⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have w678454 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w568790 := w344235 c (le_trans (le_max_left _ _) hc)
  have w285456 : (100 : ℝ) ≤ Θ := H.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w462571 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 w678454) H.step.pow_le
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w362322 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ w650868 (by norm_num)) w462571
  have w327485 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have w017283 : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ w650868 (by norm_num)
      _ ≤ sc.T := w462571
  have w889606 : w648824.w841544 sc := by
    unfold w648824.w841544
    refine ⟨w017283, le_trans H.step.w370372 key, ?_⟩
    rw [H.w370779.w314360, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg w404670.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w219738)
  have w940100 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have w775272 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have w181936 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right w775272.le w957931) H.w639505
  have w336096 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) w775272.le) H.w639505
  have hlq : Real.log q ≤ Θ := H.w221366
  have w676072 : Real.log q₁ ≤ Θ := (Real.log_le_log w775272 w181936).trans H.w221366
  have w154330 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) H.w370779.w712866
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le h1)
      _ ≤ Θ := H.step.hT
  have w203211 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, w128625, w587115⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le w404670 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) w857782)
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le w404670 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) w404670.ne'
      _ ≤ 1 + Θ := by linarith
  have w815254 : 0 < N := Nat.cast_pos.mp w128625
  obtain ⟨Q, w307765, hQ, w922543⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos w815254 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le hN1 10) w190203.le
    · push_cast
      rw [Real.log_mul w190203.ne' (pow_ne_zero _ w128625.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨w307765.ne'⟩
  have w332728 : (0 : ℝ) < Q := Nat.cast_pos.mpr w307765
  obtain ⟨Q₂, w201064, hQ₂, w563167⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos w307765 (pow_pos w815254 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le hN1 10) w332728.le
    · push_cast
      rw [Real.log_mul w332728.ne' (pow_ne_zero _ w128625.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨w201064.ne'⟩
  have w497336 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w787778 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w680938 : (q₁ : ℝ) ≤ Q := w181936.trans (le_trans (le_mul_of_one_le_right w190203.le w957931) hQ)
  have w341973 : (q₁ : ℝ) ≤ Q₂ := w680938.trans (le_trans (le_mul_of_one_le_right w332728.le w957931) hQ₂)
  have w049990 : ∀ P : w189047, P.v364617 m 0 (w355499 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.w321324 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : w551197 w sc Q' f, w648824.w464626 ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (w568790 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.w370779 H.step H.w206267 H.w530112 P hP).1
      Q' h1 h2
  have w248707 : ∀ P : w189047, P.v364617 m 0 (w355499 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.w321324 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (w568790 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.w370779 H.step H.w206267 H.w530112 P hP).2
      Q' h1 (h2.trans w910656)
  have ha : ∀ α : σ₀ × Fin (r + 1), (w620148 (w476590 r (g α.1) α.2) (1 / 2)).v364617 m 0 (w355499 η) := fun α =>
    w594127.w255512.w791517 (w148757.w717778 H.w879364 (fun k => H.depth.1 α.1 k)
      (fun k hk => w148757.w309892 H.w890138 H.depth α.1 k hk) α.2) (1 / 2)
  have w703197 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, w752278⟩ := Y.w305471
  suffices w036682 : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ) (1 / 10)) →
      ∃ w679713 : ∀ α, w551197 w sc q (ac α), (∀ α, w648824.w464626 (w679713 α)) ∧
        w623087 (w308241 q₁ Y.y) (w889322.v361912 fun α => (w679713 α).tow889322)
          ((10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact w036682 (fun α => (w515581 r (g α.1) α.2).w321324 h η) (funext fun α => by
      rw [w335953 r H.w879364 (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        w594127.w255512.w906014, w594127.w255512.w650219])
  intro ac hac
  subst hac
  choose w872185 w124710 using fun α => w049990 _ (w594127.w255512.w189786 (ha α) (1 / 10)) _
    (w594127.w255512.w650219 _ (1 / 10) h η) q w181936 hlq
  choose w791017 w446229 using fun α => w049990 _ (w594127.w255512.w791517 (ha α) (1 / 10)) _
    (w594127.w255512.w562361 _ (1 / 10) h η) q₁ le_rfl w676072
  choose w595952 w681382 using fun α => w049990 _ (w594127.w255512.w791517 (ha α) (1 / 10)) _
    (w594127.w255512.w562361 _ (1 / 10) h η) q w181936 hlq
  choose w704485 w400598 using fun α => w049990 _
    (w594127.w255512.w820370 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (w594127.w255512.w906014 (1 / 2) _ h η) q w181936 hlq
  choose w262807 w765011 using fun α => w049990 _
    (w594127.w255512.w477993 (ha α) (w594127.w255512.w189786 (ha α) (1 / 10))) _
    (w594127.w255512.w735198 _ (1 / 10) h η) q w181936 hlq
  choose w772550 w809160 using fun α => w049990 _
    (w594127.w255512.w477993 (ha α) (w594127.w255512.w791517 (ha α) (1 / 10))) _
    (w594127.w255512.w395411 _ (1 / 10) h η) q w181936 hlq
  have w272514 := fun α => And.intro (w248707 _ (ha α) _ rfl Q w680938 w497336)
    (And.intro (w248707 _ (w594127.w255512.w189786 (ha α) (1 / 10)) _
        (w594127.w255512.w650219 _ (1 / 10) h η) Q w680938 w497336)
      (w248707 _ (w594127.w255512.w791517 (ha α) (1 / 10)) _
        (w594127.w255512.w562361 _ (1 / 10) h η) Q w680938 w497336))
  have w213186 := fun α => And.intro
    (w248707 _ (w594127.w255512.w820370 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (w594127.w255512.w906014 (1 / 2) _ h η) Q w680938 w497336)
    (And.intro (w248707 _ (w594127.w255512.w477993 (ha α) (w594127.w255512.w189786 (ha α) (1 / 10))) _
        (w594127.w255512.w735198 _ (1 / 10) h η) Q w680938 w497336)
      (w248707 _ (w594127.w255512.w477993 (ha α) (w594127.w255512.w791517 (ha α) (1 / 10))) _
        (w594127.w255512.w395411 _ (1 / 10) h η) Q w680938 w497336))
  have w402946 := fun α => w248707 _ (w594127.w255512.w189786 (ha α) (1 / 10)) _
    (w594127.w255512.w650219 _ (1 / 10) h η) Q₂ w341973 w787778
  have w449749 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.w487912
    norm_num at h1 ⊢
    linarith
  have w562577 := w648824.w453285 (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η) (θ := 1 / 10) w449749 (by rw [← NNReal.coe_le_coe]; norm_num)
    w889606 w940100 ζ w872185 w791017 w595952 hζ w124710 w446229 w681382 w704485 w262807 w772550 w400598 w765011 w809160 (fun _ => w336096) (fun _ => hQ)
    (fun _ => w497336) w272514 w213186 (fun _ => Q₂) (fun _ => hQ₂) (fun _ => w787778) w402946
  have w623877 := w920300.v477383.w623087.w792382 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) w752278
  have w483964 : ∀ P : w189047, (w503295 10 (w134067 P (1 / 10))).w321324 h η =
      (10 : ℝ≥0) • fun j μ => min (P.w321324 h η j μ) (1 / 10) := fun P => by
    rw [w594127.w255512.w906014, w594127.w255512.w650219]
  have w197323 : ∀ P : w189047, (w503295 (1 / 2) (w134067 P (1 / 10) + w503295 10 (w134067 P (1 / 10)))).w321324 h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.w321324 h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.w321324 h η j μ) (1 / 10)) := fun P => by
    rw [w594127.w255512.w819292, w483964, w594127.w255512.w650219]
  have w638869 := fun α => w920341 (ha α) w703197
  have w468200 := fun α => w594127.w255512.w477993 (w594127.w255512.w189786 (ha α) (1 / 10)) (w638869 α)
  choose w679713 w745958 using fun α => w049990 _ (w638869 α) _ (w483964 _) q w181936 hlq
  choose w002325 w052822 using fun α => w049990 _ (w468200 α) _ (w197323 _) q w181936 hlq
  have w387345 := fun α => w648824.w276882 10 hQ w497336 w889606
    (w248707 _ (w594127.w255512.w189786 (ha α) (1 / 10)) _
      (w594127.w255512.w650219 _ (1 / 10) h η) Q w680938 w497336).some
    (w248707 _ (w638869 α) _ (w483964 _) Q w680938 w497336).some (w248707 _ (w468200 α) _ (w197323 _) Q w680938 w497336).some
    (w052822 α) (w124710 α) (w745958 α)
  have w480449 : ∀ α, w623087 (w889322.smul 10 (w872185 α).tow889322) (w679713 α).tow889322 (11 * w648824.v670591 sc 2) := fun α X hX =>
    ((w387345 α) X hX).trans (le_of_eq (by norm_num))
  have hpi := w920300.v477383.w623087.v361912 w480449
  have w441559 : 0 ≤ 11 * w648824.v670591 sc 2 := by unfold w648824.v670591; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * w648824.v670591 sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * w648824.v670591 sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq w441559]
  have hb := w964559 w017283
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨w679713, w745958, fun X hX => ?_⟩
  have h1 := (w920300.v477383.w623087.smul 10 (w597817 w623877 w562577)) X hX
  have h2 : dist ((w889322.smul 10 (w889322.v361912 fun α => (w872185 α).tow889322)).Y X) ((w889322.v361912 fun α => (w679713 α).tow889322).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * w648824.v670591 sc 2) := by
    rw [w347452]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((w889322.smul 10 (w889322.v361912 fun α => (w872185 α).tow889322)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have w754179 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [w754179]
  nlinarith [hbs, hs]

end w920300.v599355.w457763
