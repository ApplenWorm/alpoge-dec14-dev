module

public import P.M22158
public import P.M46757
public import P.M92004
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w820556

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.w739628


section Bounds

variable {w : w883580.w178017}

private lemma w843669 {Γ : Type} [Fintype Γ] (y : w889322 w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : w131897 → Γ, w369767 X → w225675 (y.Y X) ≤ B) : v477383.w117493 y ≤ B := by
  by_cases hX : ∃ X : w131897 → Γ, w369767 X
  · obtain ⟨X, w815779⟩ := hX
    rw [v477383.w865476 y X w815779]
    exact h X w815779
  · simp [v477383.w117493, hX, hB]

private lemma w600069 {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : w648824.w841544 sc)
    (J : w.w514595 sc q a) {X : w131897 → ZMod q} (hX : w369767 X) : w225675 (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := w648824.w348364.w929673 hT J hX
  have w404670 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg w404670 _
  nlinarith [w603083 (J.Y X)]

private lemma w923603 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, w889322 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : w131897 → Γ α), w369767 Z → w225675 ((F α).Y Z) ≤ B) (X : w131897 → ∀ α, Γ α) (hX : w369767 X) :
    w225675 ((w889322.v361912 fun α => w889322.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show w225675 (w381257 Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (w870740 _ _).trans ?_
  have w111153 := ((w834876 (E := fun α o => X o α)).mp hX).1
  calc ∑ α, w225675 (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [w889675]
        exact mul_le_mul (hc α) (hF α _ (w111153 α)) (w603083 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma w112956 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma w134942 {sc : w816080} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : w648824.w841544 sc) (J : ∀ i, w.w514595 sc (Q i) a) (v : v617641)
    (X : w131897 → w231710 (κ := κ) Q) (hX : w369767 X) :
    w225675 ((w117314 (κ := κ) J v).Y X) ≤ (Fintype.card (w536022 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact w923603 (fun α : w536022 κ m => (J α.2).tow223076.tow889322) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => w112956 m α.2) (fun α Z w512847 => w600069 hT (J α.2) w512847) (fun o => v516095 b (X o))
      (v477383.w723595 (w322240 (w958524 b)) X hX)
  | none =>
    exact w923603 (fun α : w536022 κ m => (J (Fin.rev α.2)).tow223076.tow889322)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => w112956 m α.2)
      (fun α Z w512847 => w600069 hT (J (Fin.rev α.2)) w512847) (fun o => w907778 (X o))
      (v477383.w723595 (w322240 w565681) X hX)

private lemma w629794 {sc : w816080} {g : w566519} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl w202795 C c : ℕ} (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (w054907 : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (w536022 κ m → ℤ)) (hinj : Function.Injective (w877402 𝓔 N)) {w223642 : ℝ}
    (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (w463900 : Real.log w223642 ≤ Θ ^ 2) (R : ℕ)
    (X : w131897 → w799124 𝓔 N) (w815779 : w369767 X) : w225675 ((w204465 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.w076532
  have w041374 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have w169478 : 1 ≤ κ := by
    rw [hS.w219194]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have w221876 : 0 ≤ w223642 :=
    le_trans (abs_nonneg _) (w279686 (X (Classical.arbitrary w131897)) (⟨0, w169478⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.w823281
  have w203211 : Real.log (2 * w223642 + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt w223642 1 with h1 | h1
    · have : Real.log (2 * w223642 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * w223642 + 1) ≤ Real.log 3 + Real.log w223642 := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have w773853 : (0 : ℝ) < Fintype.card (w799124 𝓔 N) := by
    have : Nonempty (w799124 𝓔 N) := ⟨X (Classical.arbitrary w131897)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (w799124 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := w112297 𝓔 hinj w279686 w221876
    have h1 : Real.log (Fintype.card (w799124 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * w223642 + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log w773853 hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * w223642 + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * w223642 + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 w203211 h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (w799124 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : w131897 → w799124 𝓔 N), w369767 Y → w225675 ((v211162 (w := w) m v (w877402 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (w730528 v (w877402 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (w799124 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := w728592 w041374 R (fun v => v211162 (w := w) m v (w877402 𝓔 N)) hF X w815779
  have w469651 : w225675 ((w204465 (w := w) 𝓔 N ϖ R).Y X) ≤ w225675 ((w954675 (w := w) 𝓔 N ϖ R).Y X) :=
    w936948 _ w815779.1 ((w954675 (w := w) 𝓔 N ϖ R).fix X w815779)
  have hb : w225675 ((w204465 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have w777271 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : w225675 ((w954675 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have w134156 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma w356535 {sc : w816080} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (w462571 : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    w648824.v670591 sc 5 * (1 + a + b) ≤ 1 := by
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w423507 : 0 ≤ Θ := by linarith
  have w671688 : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) w462571 (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w423507]
      norm_num
    linarith
  have w683248 : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ w423507 w671688 k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := w683248 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add w735590]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (w683248 4) (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w833991 : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add w735590]
    norm_num
  have w032394 : w648824.v670591 sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold w648824.v670591
    rw [Real.rpow_neg w735590.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [w032394, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem w249938 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, w223642 * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      w518834 ((g.β * sc.T) ^ c) Q' →
    ∀ w961230 : ∀ i, w.w514595 sc (Q' i) (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    w648824.v670591 sc 5 * (1 + v477383.w117493 (w453656 (κ := κ) w961230 ϖ R') + v477383.w117493 (w204465 (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w463900 Q' _ _ _ _ _ w961230 R _ _ R' _ _
  have hT := hE.w350050
  have hΘ := hS.w076532
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.w654594.2.2.2.1
    have := sc.w487912
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have w054907 : (40 : ℝ) ≤ ϖ := by
    rw [hS.w631386]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.w890138; positivity)
    nlinarith
  have w041374 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.w823281
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : w131897 → w231710 (κ := κ) Q'), w369767 Y →
      w225675 ((w117314 (κ := κ) w961230 v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (w134942 hT w961230 v Y hY).trans ?_
    have hK : (Fintype.card (w536022 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [w536022, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (w536022 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : v477383.w117493 (w453656 (κ := κ) w961230 ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine w843669 _ (by positivity) fun X hX => ?_
    have h1 := w728592 w041374 R' (w117314 (κ := κ) w961230) hF X hX
    have h2 : w225675 ((w453656 (κ := κ) w961230 ϖ R').Y X) ≤ w225675 ((w966174 ϖ R' (w117314 (κ := κ) w961230)).Y X) :=
      w936948 _ hX.1 ((w966174 ϖ R' (w117314 (κ := κ) w961230)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : v477383.w117493 (w204465 (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    w843669 _ (by positivity) fun X hX => w629794 hS w054907 𝓔 hinj w279686 w463900 R X hX
  exact w356535 hT.1 hΘ hS.w241964 hxi hum

end w920300.Filter.w820556
