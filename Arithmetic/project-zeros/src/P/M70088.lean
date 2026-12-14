module
public import P.M86618
public import P.M97304
public import P.M82399
public import P.M98020
public import P.M99222
public import P.M17259
public import P.M00916
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v193216
open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w925538 {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem w909117 {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem w219615 (hTS : w103517) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : v617641 → w889322 w (w049437 G κ m → ZMod q)) (ρ : v617641 → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (w049437 G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i))
        (v173046.v493246 (fun _ : w049437 G κ m => q') (w071925 i) (ρ (w071925 i) : ℝ≥0) (Y (w071925 i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : w049437 G κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 (α.1.2, α.2)), (∀ α, w648824.w464626 (ζ α)) →
      Le (w961946 (q := fun _ => N₁)) (w966174 ϖ Rx fun v => v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (v477383.add (w889322.w780036 (5 * m + w218967 fun v => (ρ v : ℝ≥0)))
          (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)))
        (C₀ * (C * m ^ 3 * √ε + w648824.v670591 sc 5 + o + w648824.v670591 sc 7) * √(Fintype.card (w049437 G κ m))) := by
  classical
  obtain ⟨c₀, w351247⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨w834008, w825489, w908345, hT⟩ := w351247 ce hce
  obtain ⟨w240050, w438128, cN, hN⟩ := v599355.w952985.w511849 w825489 w908345
  refine ⟨w834008, max w825489 ⌈w240050⌉₊, w908345 + cN + w825489 + 3000, ?_⟩
  intro w sc g w106278 w643445 w465659 w528228 he w889606 ε Θ m κ hε0 w316566 hη hκ hm1 hmn w394628 w263410 w886349 w612687 w285456 w641282 w671688 ϖ i₀ kl w202795
    w794563 hi₀ hϖ w407437 w171090 G _ _ _ q q' _ _ Y ρ w232560 w013825 w402867 w142431 w812362 Rx o w041158 N₁ _ w025253 w099573 ζ hζ
  set C : ℕ := max w825489 ⌈w240050⌉₊ with w517777
  set c : ℕ := w908345 + cN + w825489 + 3000 with w839225
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w825135 : (w825489 : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have w280907 : w240050 ≤ (C : ℝ) := (Nat.le_ceil w240050).trans (by exact_mod_cast le_max_right _ _)
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w643445.2.2.1
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ w813904).trans w465659
  have w652479 : w386538 w908345 sc g sc.T := w883580.w386538.w635123 w643445 w857782 (by omega)
  have w199666 : (g.β * sc.T) ^ w908345 ≤ sc.G := (pow_le_pow_right₀ w813904 (by omega)).trans w465659
  have w025134 : sc.G ^ w908345 ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by omega)).trans w528228
  have w517208 : Θ ^ w908345 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w671688
  have w169478 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have w667448 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, w410287, w487626, hNB, w463522, w179626⟩ := hN (C : ℝ) w280907 c (by omega) sc.T ε κ m N₁ q' w879478 hε0 w316566
    hm1 w169478 w667448 (by rw [hcast]; exact_mod_cast w025253) (by exact_mod_cast w099573)
  haveI : NeZero N := ⟨by omega⟩
  have w587115 : Real.log N ≤ Θ := by
    have w595136 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log w595136 (w410287.trans w402867)).trans w142431
  obtain ⟨𝓔, -, hinj, w240261, w264725⟩ := hT w sc g w106278 w652479 w199666 w025134 he w889606 ε Θ m κ hε0 w316566 hη hκ hm1 hmn w394628
    w263410 w886349 w612687 w285456 (w825135.trans w641282) w517208 ϖ i₀ kl w202795 w794563 hi₀ hϖ w407437 w171090 N w487626 w587115
  have w354342 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138.le; positivity)
  have w092456 : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le w195375 w354342
    rw [hϖ]
    linarith
  have w442247 : Θ ^ w825489 * 100 ≤ sc.T := by
    have h1 : Θ ^ w825489 * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ w650868 (by omega)).trans w671688
    have h2 : (0 : ℝ) ≤ Θ ^ w825489 := by positivity
    exact (mul_le_mul_of_nonneg_left w285456 h2).trans h1
  have w845218 : (0 : ℝ) ≤ ϖ := ϖ.2
  have w070453 : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul w092456 w879478 (by norm_num) w845218]
  have hR1 : (ϖ : ℝ) * Θ ^ w825489 ≤ (⌈(ϖ : ℝ) * Θ ^ w825489⌉₊ : ℕ) := Nat.le_ceil _
  have w043364 : ((⌈(ϖ : ℝ) * Θ ^ w825489⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ w825489 by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ w825489 * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left w442247 w845218
    linarith [h1, h3, w070453]
  obtain ⟨-, -, -, w974735⟩ := w264725 _ hR1 w043364
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (w049437 G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have w909052 : (0 : ℝ) ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  have w134156 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := w925538 w650868 (k := 3) (n := 1000) (by norm_num) (by omega) w671688
    convert this using 2 <;> norm_num
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := w925538 w650868 (k := 2) (n := 100) (by norm_num) (by omega) w671688
    convert this using 2 <;> norm_num
  have w327485 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ w650868 (by omega)).trans w671688
  obtain ⟨w196329, w917193, w076088, w731313⟩ := w909117 w285456
  have hM : (Fintype.card (w049437 G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right w812362 (by linarith)).trans w917193).trans w134156
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [w013825 v]
  have hS : Real.log (∏ _α : w049437 G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ w134156
    have w308160 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (w049437 G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul w812362 w142431 w308160 (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have w245098 : ∀ v, v477383.v974137 (v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : w049437 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine v477383.w132258 (v173046.w201624 (q' := fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [w013825 v]
  have hle : ∀ v, Le (w690536 𝓔 N) (v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (w889322.v361912 fun _ : G => v477383.w062687 (ρ v : ℝ≥0) id (v211162 (w := w) m v (w877402 𝓔 N)))
      (w648824.v670591 sc 5 * √(Fintype.card (w049437 G κ m) : ℝ)) := fun v =>
    v477383.w879698 (w296331.w421138 w889606 v 𝓔 N _ Θ hinj w240261 hNB w402867 w142431 w285456 (ρ v)
      (w013825 v) (hr v) hM (Y v)) (le_mul_of_one_le_right w909052 hM1)
  have w437587 : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let w641096 : v617641 → Prop := fun v => ∃ i : Fin 3, w071925 i = v
  let x : v617641 → w889322 w (∀ _ : w049437 G κ m, ZMod q') := fun v =>
    if w641096 v then v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v) else v477383.v665726
  have hxB : ∀ i : Fin 3, x (w071925 i) =
      v173046.v493246 (fun _ : w049437 G κ m => q') (w071925 i) (ρ (w071925 i) : ℝ≥0) (Y (w071925 i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have w768060 : ∀ v, v477383.v974137 (x v) (Real.log (∏ _α : w049437 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases w573381 : w641096 v
    · have hxv : x v = v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos w573381
      rw [hxv]
      exact w245098 v
    · have hxv : x v = v477383.v665726 := if_neg w573381
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [v477383.v665726, dist_self, zero_add]
      exact mul_nonneg w437587 (by unfold w001460; positivity)
  have hle' : ∀ v, Le (w690536 𝓔 N) (x v)
      (w889322.v361912 fun _ : G => v477383.w062687 (ρ v : ℝ≥0) id (v211162 (w := w) m v (w877402 𝓔 N)))
      (w648824.v670591 sc 5 * √(Fintype.card (w049437 G κ m) : ℝ)) := by
    intro v
    by_cases w573381 : w641096 v
    · have hxv : x v = v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos w573381
      rw [hxv]
      exact hle v
    · have hxv : x v = v477383.v665726 := if_neg w573381
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [v477383.v665726, dist_self]
      exact mul_nonneg w909052 (Real.sqrt_nonneg _)
  have w841831 : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases w573381 : w641096 v
    · obtain ⟨i, rfl⟩ := w573381
      rw [hxB i]
      exact w041158 i
    · have hxv : x v = v477383.v665726 := if_neg w573381
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := w041158 0 X hX
      refine ⟨0, w357961.w080701.w936444.w624076 (by positivity), ?_⟩
      have h0 : (w889322.smul (w364621 v) (v477383.v665726 : w889322 w (∀ _ : w049437 G κ m, ZMod q'))).Y X = 0 := by
        simp [w889322.smul, v477383.v665726]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := w974735 G (fun _ => q') x ρ (w648824.v670591 sc 5) (Real.log (∏ _α : w049437 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    w232560 hS hΛ w013825 (fun _ => hNB) w768060 Rx o w841831 hle' N₁ w463522 w179626 ζ hζ
  have w539097 : w966174 ϖ Rx x = w966174 ϖ Rx fun v => v173046.v493246 (fun _ : w049437 G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold w966174
    simp only [hxB]
  rw [w539097] at hx
  refine v477383.w879698 hx ?_
  have h1 : (w825489 : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have w646646 : (0 : ℝ) ≤ √(Fintype.card (w049437 G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) w646646

end w920300.v193216
