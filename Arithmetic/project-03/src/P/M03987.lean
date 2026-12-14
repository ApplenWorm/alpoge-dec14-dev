module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

theorem w855726 (w952475 : w993199) {n d k r K h e t₀ : ℕ} {κ β w844682 la lm w573261 G J lam s : ℝ}
    (hG : w526686 n d k r K h e t₀ (κ + β) β) (hlH : 0 < w844682) (w513829 : J = 4 * ((d : ℝ) + 2) * w844682)
    (w605702 : lam = w844682 / J) (hs : s = 1 / ((K : ℝ) + e)) (w300052 : 0 ≤ la) (hla : 2 * k * la ≤ w844682) (w427559 : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * w844682) (hlu : w844682 - la ≤ w573261) (w816495 : lm - la - (d - κ) * w844682 + 3 / 2 * β * w844682 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682)) + 1 / k ≤
        (K * w573261 + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, w430520, hn, -, -, w284538, hdk, hrk, -, hdt, -, -, hnr, -, w800715⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have w021406 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast w430520
  have w053207 : (K : ℝ) + e ≤ k := by exact_mod_cast w284538
  have w499992 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have w532320 : (0 : ℝ) < k := by linarith
  have w434761 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w539654 : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have w281186 : 0 < J := by rw [w513829]; positivity
  have w001029 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [w605702, w513829]; field_simp
  have w740422 : 0 ≤ lam := by rw [w001029]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) w053207
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w337634 : (r : ℝ) ≤ k := by nlinarith
  have w916578 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have w814361 : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ w532320]
    nlinarith
  have w458178 : 0 ≤ la / w844682 := div_nonneg w300052 hlH.le
  have hη : la / w844682 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have w333829 : la / w844682 ≤ β / 2 := by
    calc la / w844682 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have w887682 : la / w844682 ≤ s / 2 := by
    calc la / w844682 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have w646646 : 0 ≤ lm / w844682 := div_nonneg w427559 hlH.le
  have hM : lm / w844682 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have w983444 : (1 - la / w844682) * w844682 ≤ w573261 := by
    have : (1 - la / w844682) * w844682 = w844682 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / w844682 - la / w844682 - (d - (κ + β)) + β / 2) * w844682 ≤ G := by
    have : (lm / w844682 - la / w844682 - (d - (κ + β)) + β / 2) * w844682 = lm - la - (d - κ) * w844682 + 3 / 2 * β * w844682 := by
      field_simp; ring
    rw [this]; exact w816495
  have w137697 := w952475 d K e t₀ k (κ + β) β (la / w844682) s w844682 (lm / w844682) w573261 G (by omega) hs w458178 w333829 w887682 hlH.le w646646
    hM ht₀ (by exact_mod_cast w532320) w983444 hG' w800715
  have w361782 : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg w740422 ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ w281186]
    have w129739 : lam * J = w844682 := by rw [w605702]; field_simp
    have w492424 : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * w844682 / k := by rw [w513829]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682)) + 1 / k) * J =
        (1 + s) * (K + e) * w844682 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682) * w844682 + 4 * ((d : ℝ) + 2) * w844682 / k := by
      rw [add_mul, w492424]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682)) := by ring
      rw [this, w129739]; ring
    rw [this]
    exact w137697

theorem w310246 {n d k r K h e t₀ : ℕ} {κ β w844682 lx ly J lam s : ℝ} (hG : w526686 n d k r K h e t₀ κ β)
    (hlH : 0 < w844682) (w246520 : w844682 ≤ lx) (w331628 : w844682 ≤ ly) (w513829 : J = 4 * ((d : ℝ) + 2) * w844682) (w605702 : lam = w844682 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, w430520, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have w021406 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast w430520
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have w499992 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have w281186 : 0 < J := by rw [w513829]; positivity
  have w001029 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [w605702, w513829]; field_simp
  have w740422 : 0 ≤ lam := by rw [w001029]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have w122819 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) w021406
  refine ⟨mul_nonneg w740422 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [w605702]; exact div_le_div_of_nonneg_right w246520 w281186.le
  have hy : lam ≤ ly / J := by rw [w605702]; exact div_le_div_of_nonneg_right w331628 w281186.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have w722886 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have w721173 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left w122819 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) w499992
      _ = 1 * lam := by rw [w001029, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' w740422
  push_cast at hx3 w722886 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end w439130.v447140
