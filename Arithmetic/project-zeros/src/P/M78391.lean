module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M39481
public import P.M66799
public import P.M99748
public import P.M35155

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

private theorem w553430 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : w211475 η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < w355499 η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have w578897 : k ≤ -1 := by omega
    have w053627 : (k : ℝ) ≤ -1 := by exact_mod_cast w578897
    have w809222 : (k : ℝ) * η < 0 := by nlinarith
    have w963490 := Real.exp_lt_exp.mpr w809222
    rw [Real.exp_zero] at w963490
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have w643135 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (w355499 η : ℝ) := by
      unfold w355499
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((w355499 η : ℤ) : ℝ) := by
      push_cast
      linarith
    have w911673 : k + 1 < w355499 η := by exact_mod_cast h5
    omega

private theorem w404016 {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem w820638 {ce c c' : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : w665743.w864537 ce c' B x sc h) : w665743.w864537 ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.w935568
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.w487912, hs.w804391, hs.w669941, (pow_le_pow_right₀ hT hc).trans hs.w712866,
    (pow_le_pow_right₀ w646872 hc).trans hs.w406919, (pow_le_pow_right₀ w646872 hc).trans hs.w659948, hs.w537392, ?_, hs.w272391,
    hs.w771002, (pow_le_pow_right₀ w646872 hc).trans hs.w919198, (pow_le_pow_right₀ hG hc).trans hs.w445622, hs.w314360, hs.w849148⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem w879485 {P K Wo L h X D w268332 w445784 C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (w887118 : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (w236722 : w268332 ≤ h)
    (w294159 : w445784 ≤ 2 * h) :
    P * (10 * (D + w268332)) + w445784 ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * w268332 ≤ P * h := mul_le_mul_of_nonneg_left w236722 hP0
  have w560602 : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have w531508 : h ≤ h * (P * K) := le_mul_of_one_le_right hh w560602
  have w142267 : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have w955566 : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, w531508, w142267, a7, w955566]

set_option maxHeartbeats 800000 in
theorem w320753 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w801927 em X : ℝ),
    w665743.w864537 ce c B x sc h → 1 ≤ x → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → w211475 η m g →
    (∀ α k, w314079 η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), w189047.wt (w620148 (w476590 r (g α.1) α.2) (1 / 2)) η m 0 (w355499 η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ w801927 → w801927 ≤ sc.T ^ (1 / 100 : ℝ) →
    w682268 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) w801927 em →
    ∃ S : w737879 w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => w515581 r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), w189047.wt (w515581 r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + w648824.v670591 sc 9)
        (C * δ₁ + C * em + w648824.v670591 sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * w801927 + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), w551197 w sc (2 ^ eq₂) ((w515581 r (g α.1.1) α.2).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 S.y (w889322.v361912 fun α => (ζ α).tow889322)
          ((10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨w269188, C₇, w887118, w679507⟩ := w595429 hH
  refine ⟨w269188, fun ce hce => ?_⟩
  obtain ⟨w114470, w037858⟩ := w679507 ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C w491196 => ?_⟩
  refine ⟨max (max (w114470 + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have w220880 : w114470 + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have w256265 : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have w335812 : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ w801927 em X
    hS hx hSt w621878 w814361 w195375 hr1 hrm hmn w531083 w054873 w713276 hk₀ w882852 hq hq₁ heq w588463 w814395 w109557 w027216 w214124 w378312 w862039 w373984 w393929
    w012489 w817884 e0 e1 δ0 w383021 w851666 w783415 w993342 w776087 w115600 hUp
  have w472491 : w114470 ≤ cc := by omega
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w048194 : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ w650868 hk).trans hSt.pow_le
  have w671688 : Θ ≤ sc.T := by simpa using w048194 1 (by omega)
  have w313674 : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ w857782 hk).trans hS.w712866
  have w420040 : (1 : ℝ) ≤ h := by simpa using w313674 0 (by omega)
  have w133326 : (0 : ℝ) < h := by linarith
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w458178 := hSt.w910063
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w032394 : 0 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591
    exact Real.rpow_nonneg w735590.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have w350689 : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr w350689
  have w115471 := w820638 hx w472491 hS
  have w421612 : v274379 w114470 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ w650868 w472491).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have w434895 : sc.Y ^ sc.n * (h * sc.T) ^ w114470 ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w306346 w472491) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ w114470 < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have w142431 : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨w603076, ζ, hζ, w752278⟩ := w037858 Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) w801927 em w115471 w421612 w814361 w195375 w458178 hSt.w536597 hr1 w531083 w054873 hk₀ hmn w882852 hq' w434895 w142431
    w588463 w814395 w713276 hrn rfl w109557 w027216 w012489 w817884 δ0 w383021 w851666 w783415 w993342 w776087 e0 e1 w115600 hUp
  have w624816 : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans w862039
  have hN1 : 1 ≤ N'' := by exact_mod_cast w624816
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr w624816
  have w977415 : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have w181890 : w142918 (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have w240912 : sc.T ^ 6 ≤ h := w313674 6 (by omega)
    have w798747 : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (w048194 5 (by omega))
    have w070093 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
    have w523725 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg w735590.le 2) w420040
    refine ⟨by linarith, by norm_num at w798747 ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have w734877 : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [w734877]
      exact mul_le_mul_of_nonneg_right w240912 (by positivity)
    · rw [div_le_one w735590]
      exact w857782
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg w133326.le (pow_nonneg w735590.le 2)) w420040
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg w133326.le (pow_nonneg w735590.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ w306346 (by omega)
        _ ≤ sc.ω.Λ := hS.w659948
  have w110035 : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have w578897 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le w650868 (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ w650868 (by omega)
    have w042049 : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have w182631 : Θ ^ (k + 2) ≤ sc.T := w048194 _ (by omega)
    have w682313 : 0 ≤ Θ ^ (k + 1) := by positivity
    have w734003 : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have w868376 : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) w682313
    linarith
  have w266954 : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans w862039
  have w979487 : (N'' : ℝ) * (10 * (D + sc.T ^ w114470)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) w393929
    have := pow_le_pow_right₀ w857782 w472491
    linarith
  have w102513 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg w735590.le _
  have w750126 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w122121 : o ≤ 1 := w817884.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  have w423317 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le w887118 hsa
    rw [ha, hK] at this
    linarith
  have w600903 : 0 ≤ 10 * δ + w648824.v670591 sc 9 := by linarith
  have w864884 : 0 ≤ C₇ * δ₁ + C₇ * em + w648824.v670591 sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) w783415
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) w993342
    linarith
  obtain ⟨I', hI'⟩ := w737879.w427422 w181890 N'' hN1 w110035 w373984 w979487 w266954 w423317 w600903 w864884 w603076
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), w189047.wt (w620148 (w476590 r (g α.1) α.2) (1 / 2)) η m 0 (w355499 η)) =
      ∑ α : σ₀ × Fin (r + 1), w189047.wt (w515581 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact w621045 w458178 hr1 hrm (fun k => w531083.1 α.1 k) (w553430 w458178 w531083 α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), w189047.wt (w515581 r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), w189047.wt (w515581 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    w404016 (fun α => w189047.wt (w515581 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), w189047.wt (w620148 (w476590 r (g α.1) α.2) (1 / 2)) η m 0 (w355499 η) with w909655
  have w317100 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have w694113 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos w735590
      linarith
    have w033666 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have w574061 : sc.T ^ 6 ≤ h := w313674 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left w033666 (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ w114470)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), w189047.wt (w515581 r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact w879485 w624816 hK1 w133326.le w214124 w887118 w491196 w378312 (w313674 w114470 (by omega)) w317100
  have w307251 : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [w977415]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have w800707 : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ w154330
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w491196 (by positivity)) w154330
  have w782733 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have w456038 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w475049 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have w303567 : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left w102513 hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, w475049]
    linarith
  have w068953 : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [w977415]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - w114470 * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (w114470 : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast w472491) w154330
    linarith
  have w044624 : C₇ * δ₁ + C₇ * em + w648824.v670591 sc 9 ≤ C * δ₁ + C * em + w648824.v670591 sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) w783415
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) w993342
    linarith
  have w028973 : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', w948653⟩ := w827267 I' hD' w307251 w782733 w068953 hUt (le_refl _) w044624 (le_refl _) w028973
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [w948653]
  have w183632 : 0 ≤ (10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ w183632 w752278
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end w920300.v599355.w148757
