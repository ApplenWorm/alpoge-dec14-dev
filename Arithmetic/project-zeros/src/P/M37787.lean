module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M05341
public import P.M60352
public import P.M18009
public import P.M67785
public import P.M27969
public import P.M63204
public import P.M36219
public import P.M97923
public import P.M22317
public import P.M42113

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

private theorem w597045 {w : w178017} {Γ : Type} [Fintype Γ] {ξ ζ : w889322 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem w932756 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => w961946 a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [w961946] at this
    exact add_right_cancel this
  · funext α
    simp only [w961946, sub_add_cancel]

private abbrev w840240 {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, w961946 d.2 c)

private theorem w986510 {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => w840240 d c := by
  have hb := w932756 (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [w840240, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem w099984 {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => w502544 p c := by
  have hb := w932756 (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [w502544, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem w665871 {T τ S : ℝ} (hT : 2 ≤ T) (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : w883580.w001460 τ S ≤ (T ^ 2)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  unfold w883580.w001460
  have w341115 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w551961 hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    have w727708 : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← w727708]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have w438600 : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have w265392 : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have w727708 : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have w734877 : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [w727708] at w341115
  rw [w734877] at w438600
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem w053257 {sc : w816080} (hT : w648824.w841544 sc) {w801927 τ : ℝ}
    (hΛ : w801927 ≤ sc.T ^ (1 / 100 : ℝ)) (w551961 : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (w801927 * w883580.w001460 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + w648824.v670591 sc 3) +
        (w801927 + 20) * w883580.w001460 τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * w648824.v670591 sc 4 + w648824.v670591 sc 1) * s ≤
      w648824.v670591 sc 9 * s := by
  have w715732 : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have w639119 : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w399561 : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := w399561 (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have w077346 := w665871 (by linarith) (by positivity) le_rfl hS hS0
  have w648381 := w665871 (by linarith) w551961 hτ hS hS0
  have w609081 : w801927 ≤ sc.T := le_trans hΛ (w399561 (by norm_num))
  have w451691 : (0 : ℝ) ≤ w883580.w001460 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have w214775 : (0 : ℝ) ≤ w883580.w001460 τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have w088816 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : w801927 * w883580.w001460 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← w088816]; exact mul_le_mul w609081 w077346 w451691 w404670.le
  have hB : (w801927 + 20) * w883580.w001460 τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← w088816, ← mul_assoc]; exact mul_le_mul (by linarith) w648381 w214775 (by linarith)
  have w032394 : ∀ k : ℕ, w648824.v670591 sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have w908112 : ∀ k : ℕ, k ≤ 4 → w648824.v670591 sc k ≤ w648824.v670591 sc 4 := fun k hk => by
    rw [w032394, w032394]
    apply Real.rpow_le_rpow_of_exponent_le w857782
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have w706548 : sc.T⁻¹ ≤ w648824.v670591 sc 4 := by
    rw [w032394, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w206190 : 11 * w648824.v670591 sc 4 ≤ w648824.v670591 sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans w639119 (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
    rw [w032394, w032394]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add w404670]; ring_nf
  have he1 := w908112 1 (by norm_num)
  have w166399 := w908112 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ w648824.v670591 sc 1 := by rw [w032394]; positivity
  have w471135 : (0 : ℝ) ≤ w648824.v670591 sc 3 := by rw [w032394]; positivity
  have w179835 : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg w179835 w471135) w179835)]

private theorem w726104 {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : w816080} {h η : ℝ}
    {M : ℕ} (hS : w665743.w864537 ce c B x sc h) (hst : v274379 c Θ sc h η M) :
    w648824.w841544 sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have w285456 : (100 : ℝ) ≤ Θ := hst.ge
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w462571 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc) hst.pow_le
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by norm_num)) w462571
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans w650868 w671688
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w036682 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ w650868 (by norm_num)) w462571
  refine ⟨⟨?_, le_trans hst.w370372 w036682, ?_⟩, w036682, ?_, w857782⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) w285456 _
      _ ≤ sc.T := w462571
  · rw [hS.w314360, Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right w671688 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem w382649 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    ∀ ζ : ∀ α, w551197 w sc q₃ ((b α).w321324 h η), (∀ α, w648824.w464626 (ζ α)) →
      Le w502544 (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322))
        ((C * δ₁ + C * em + w648824.v670591 sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨w524458, w513829⟩ := w049055.w036162 hH
  obtain ⟨w447326, hM⟩ := w806405 hH
  refine ⟨max (max w524458 w447326) 20, 3, fun ce hce => ?_⟩
  obtain ⟨w175595, w277847⟩ := w513829 ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨w335936, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max w175595 w335936) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y ζ hζ
  obtain ⟨hT, w671688, w295381, w857782⟩ :=
    w726104 (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.w370779 H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names w671688
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) h'
  have w552110 : (q₃ : ℝ) ≤ q₁' := hle H.w014003
  have w371934 : (q₁' : ℝ) ≤ q₁ := hle H.w072587
  have w181936 : (q₁ : ℝ) ≤ q := hle H.w639505
  have w463900 : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.w221366 w671688)
  have w031389 := w277847 c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ w943200 w801927 em H
  have J₁ : ∀ α, w.w514595 sc q₁ ((b α).w321324 h η) := fun α =>
    (w031389 α q₁ (le_trans w552110 w371934) w181936).some
  have J₁' : ∀ α, w.w514595 sc q₁' ((b α).w321324 h η) := fun α =>
    (w031389 α q₁' w552110 (le_trans w371934 w181936)).some
  have J₀ : ∀ α, w.w514595 sc q ((b α).w321324 h η) := fun α =>
    (w031389 α q (le_trans w552110 (le_trans w371934 w181936)) le_rfl).some
  choose ζ₁ w959079 hζ₁ using fun α => w648824.w985539 hT (w463900 q₁ w181936) (J₁ α)
  choose w789397 w917631 w064410 using fun α => w648824.w985539 hT (w463900 q₁' (le_trans w371934 w181936)) (J₁' α)
  have h1 := w648824.w545983 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.w639505)
    (fun _ => H.w104736) (fun _ => H.w072587)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) H.w072587
  have h2 := v477383.w958393 h1 (w951242.w380149 (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ w789397 hζ₁ w064410 (fun _ => hq4) (fun _ => H.w639505)
    (fun _ => w463900 q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (w648824.w549808 q₁' q₃) (w789397 α).tow889322 (ζ α).tow889322 (w648824.v670591 sc 1) := fun α => by
    rw [w917631 α]
    exact w648824.w719659 (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.w072587 (w463900 q₁ w181936) (J₁ α) (hζ α)
      H.w014003 (w463900 q₁' (le_trans w371934 w181936)) hT
  have hpi : Le w961946 (w889322.v361912 fun α => (w789397 α).tow889322) (w889322.v361912 fun α => (ζ α).tow889322)
      (Real.sqrt (∑ _α : σ, w648824.v670591 sc 1 ^ 2)) := v477383.w361091 hfc
  have w672386 := w051597.w396166 (v477383.w196144 hpi (1 / 2))
    (w650351 (Φ := Box fun _ : σ => q₁)) (act' := w840240) w986510 (fun _ _ => rfl)
  have hpz := w051597.w076592 (w := w) (act := (w840240 : _ → (Box fun _ : σ => q₃) → _)) w986510
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have w081924 := v477383.v637389 hpz w672386
  have w046396 : w889322.box (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (w789397 α).tow889322)) =
      v477383.add (w062687 (1 / 2) Prod.fst (v665726 : w889322 w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (v663963 Prod.snd w650351 (w889322.smul (1 / 2) (w889322.v361912 fun α => (w789397 α).tow889322))) := by
    apply w597045
    funext Z
    simp [w889322.box, w889322.w076975, v477383.add, w889322.w883630, w062687, v665726, v663963, w889322.v663963, w889322.w780036, w889322.smul]
  have w579418 : v477383.add (v665726 : w889322 w (Box fun _ : σ => q₃)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322)) =
      w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322) := by
    apply w597045
    funext X
    simp [v477383.add, w889322.w883630, v665726]
  rw [w579418, ← w046396] at w081924
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  have w937782 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have w809249 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have w551961 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have w133335 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ w937782]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.w014003 (inv_nonneg.mpr w809249.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := w295381
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans w133335 (inv_le_one_of_one_le₀ (one_le_pow₀ w857782))
  have hW := w244832.w084408 (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast w552110)
  have h3 := v477383.w544287 (act := w648824.w727154) (w840240 := w840240) (w647265 := w502544) h2 w081924 w099984 w551961 hτ1
    (by convert hW) hMod
  refine v477383.w879698 h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have w801486 : (0 : ℝ) ≤ w648824.v670591 sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, w648824.v670591 sc 1 ^ 2) = w648824.v670591 sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq w801486,
      mul_comm]
  have htail := w053257 hT H.w255998 w551961 w133335 hs1
  rw [hsq]
  rw [H.w127782]
  have hem := mul_le_mul_of_nonneg_left hs1 H.w828084
  have hd := mul_nonneg H.w983140 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end w920300.v599355.w594127
