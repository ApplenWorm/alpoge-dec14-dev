module

public import P.M09698
public import P.M94747
public import P.M92182
public import P.M61701
public import P.M71475
public import P.M17463
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w039189

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w920300.w047857 w920300.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁)), w369767 (fun o => (X o, D o)) →
        dist ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X)
          ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y fun o => w137588 (X o) (D o)) ≤
          w648824.v670591 sc 3) →
      v477383.w117493 (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)) ≤ w648824.v670591 sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := w604823.w775305 hH
  obtain ⟨C₃, c₃, w194011⟩ := w598763.w154711
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q _ w146387 w376242 J hyp
  classical
  have w754179 : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have w870312 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (w754179.trans hE.w350050.1)
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  by_cases hX : ∃ X : w131897 → w799124 𝓔 N, w369767 X
  swap
  · simp only [v477383.w117493, dif_neg hX]
    exact w337467
  obtain ⟨X₀, w640087⟩ := hX
  have w186227 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have w821773 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.w421817]
  have w957931 : 0 < sc.T ^ 10 := pow_pos w404670 10
  have w690640 : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ w186227
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ w857782 (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.w265841
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos w404670 (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, w019327⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ w957931]
    linarith
  have w667448 : 1 ≤ N₁ := by
    rw [w019327]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have w690305 : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← w019327, le_div_iff₀ w957931] at h
    exact h
  have w081675 : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← w019327] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast w667448
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ w957931] at h3
    linarith
  obtain ⟨D, w575570, w793388⟩ := w264918 (w536022 κ m → ZMod N₁) w640087.1
  have hXD : w369767 (fun o => (X₀ o, D o)) := w250976.2 ⟨w640087, w575570, w793388.symm⟩
  have hf : Function.Bijective (fun p : w799124 𝓔 N × (w536022 κ m → ZMod N₁) => (w137588 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((w065548.w866674.w101127 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (w065548.w866674.w101127 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have w815779 : w369767 (fun o => w137588 (X₀ o) (D o)) :=
    w063112.w812984 (E := (fun o => w137588 (X₀ o) (D o))) (E' := D) (w369767.comp hXD (w322240 hf))
  have w509199 : dist ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ≤ w648824.v670591 sc 3 := hyp N₁ w690305 X₀ D hXD
  have hu0 : ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀).v463997 = 0 := (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).mean X₀ w640087
  have w186282 : v050344 X₀ ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀) := (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).fix X₀ w640087
  have w118788 : w530770 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀) ≤ w648824.v670591 sc 4 * w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj w223642 w526254 w594416
      Q (fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)) w376242 J N₁ w690305 w081675 X₀ D hXD _ hu0 w186282
  have hnx : w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w194011 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 Q w376242 J _ w815779
  have hsq : w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ^ 2 ≤ w530770 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) := w228892.w404804 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322) _ w815779
  have w247376 : w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀) = w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) := by
    rw [← v477383.w865476 (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)) X₀ w640087, ← v477383.w865476 (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)) (fun o => w137588 (X₀ o) (D o)) w815779]
  rw [v477383.w865476 (v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)) (fun o => w137588 (X₀ o) (D o)) w815779]
  have w961853 : 0 ≤ w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) := dist_nonneg
  have w985184 : w530770 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ≤ w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) * w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) := (abs_le.1 (w248048 _ _)).2
  have hvx : w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ≤ w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le w961853 with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, w985184]) h
  have hsub := (abs_le.1 (w366186 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀))).2
  have hdist : dist ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y X₀) ≤ w648824.v670591 sc 3 := by
    rw [dist_comm]
    exact w509199
  have w137697 : w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ^ 2 ≤ w648824.v670591 sc 4 * w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) + w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) * w648824.v670591 sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [w247376] at w118788
    linarith
  have w166399 : w648824.v670591 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold w648824.v670591
    norm_num
  have w908112 : w648824.v670591 sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold w648824.v670591
    norm_num
  have w500841 : w648824.v670591 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold w648824.v670591
    norm_num
  have w341115 : w648824.v670591 sc 3 ≤ w648824.v670591 sc 4 := by
    rw [w166399, w908112]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w962917 : 0 ≤ w648824.v670591 sc 3 := Real.rpow_nonneg w404670.le _
  have w323217 : 0 ≤ w648824.v670591 sc 4 := Real.rpow_nonneg w404670.le _
  have w630199 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have hb : w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ^ 2 ≤ 2 * w648824.v670591 sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : w648824.v670591 sc 4 * w225675 ((v477383.w145985 1 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)).Y (fun o => w137588 (X₀ o) (D o))) ≤ w648824.v670591 sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) w323217
    have h2 : w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y (fun o => w137588 (X₀ o) (D o))) * w648824.v670591 sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 4 :=
      mul_le_mul hnx w341115 w962917 w630199
    linarith
  have w036682 : 2 * w648824.v670591 sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ w648824.v670591 sc 5 ^ 2 := by
    rw [w908112, w500841]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.w350050.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add w404670 _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add w404670, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg w404670.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero w337467 (hb.trans w036682)

end w920300.Filter.w039189
