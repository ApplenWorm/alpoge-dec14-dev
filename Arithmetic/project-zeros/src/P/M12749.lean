module
public import P.M91130
public import P.M72078
public import P.M27736
public import P.M83444
public import P.M95797
public import P.M90802
public import P.M67785
public import P.M01033
public import P.M45241

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

theorem w504050 (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : w816080) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → w648824.v670591 sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have w423507 : 0 < Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have w970366 : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos w423507 _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add w423507, Real.rpow_neg_one, div_eq_mul_inv]
  have w032394 : w648824.v670591 sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold w648824.v670591
    have w735590 : 0 < Θ ^ c := pow_pos w423507 c
    have w403635 : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos w735590 hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le w650868 (by rw [w403635]; linarith)
  rw [hsplit] at w032394 ⊢
  have w573381 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right w573381 (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem v388482 (hH : w883580.w416668) (hT : w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080)
    (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N], ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : w536022 κ m, w.w514595 sc (2 ^ e) ((w891380 η m α.2).w321324 h η),
        Le (w870006 𝓔 N (2 ^ e)) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w204465 (w := w) 𝓔 N (w964453 h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (w536022 κ m))) := by
  obtain ⟨w833587, w643367⟩ := w153456.w981261 hH
  obtain ⟨w956120, hL2⟩ := w153456.w778680 hH hT
  refine ⟨max w833587 w956120, fun ce hce w779472 cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := w643367 ce (le_trans (le_max_left _ _) hce) w779472
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := w358651.w200852 hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := w504050 A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS 𝓔 hE e w462571 hlo w974735 J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.w069231) hS.w370779.w804391)).le
  have w431313 : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have w398000 : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have w493837 : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have w060483 : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have w148024 : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have w268732 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.w076532])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) w268732) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.w018422]
  obtain ⟨w156420, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ w493837 B x w sc h η ε Θ m κ kl w202795 N R hS _ hi₀ e w974735
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.w076532])) hS.w817031
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w370779.w712866
  have w032940 : (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) w462571
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ w857782 w148024
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have w556393 := hc₁ B x w sc h η ε Θ m κ kl w202795 N R (hS.mono hx le_rfl w431313) e q hlo w974735 hq₁ hq₂
    (fun _ => v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 _ w202795)
      fun i => if i ∈ w153456.w766293 η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ w202795 then m else 0)
    (fun _ => w156420) (fun _ => J₀) 𝓔 hE w032940
  have L2 := hc₂ B x w sc h η ε Θ m κ kl w202795 N R (hS.mono hx le_rfl w398000) _ le_rfl hi₀ e q hlo w974735 hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.w219194]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (w536022 κ m) := by
    have : 0 < Fintype.card (w536022 κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact w879698 (w257263 (w920738 w556393 (5 * m)) L2) (hc₄ _ w060483 sc Θ _ hS.w076532 hS.w817031 hcard)

end w920300.Base
