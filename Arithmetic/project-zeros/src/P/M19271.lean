module

public import P.M68071
public import P.M28661
import P.M62551
import P.M80661
import P.M10674
import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w357961 w357961.w080701 w903466 v767560

variable {K : Type} [Field K] (W : w058570 K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem w256818 {c : w131897 → Δ} (hc : Loc c) (ρ : ℝ≥0) : v050344 c (ρ • w851296 W c) :=
  (w140289 c).1.smul ρ _ (w866599 hc)

theorem w019281 : w521195 (0 : W.M.F) := fun p _ => by simp

theorem w562952 {c : w131897 → Δ} (hc : Loc c) (ρ : ℝ≥0) : w521195 (ρ • w851296 W c) :=
  (w386961 hc).smul ρ

theorem w756326 (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← w224828, one_smul]

theorem w208187 {Z : w131897 → Θ} {c : w131897 → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (w254376 : w521195 x)
    (hx : v050344 Z x) (m : ℝ≥0) : (x ⊞₂ w851296 W c) ⊞₂ m • w851296 W c = x ⊞₂ (1 + m) • w851296 W c := by
  have h := (w986775 hZc w254376 (w019281 W) (by rwa [w360789]) hx (w140289 Z).1.zero (w866599 (W := W) hc)
    (w256818 W hc m)).2.2
  rw [w305512, w360789] at h
  rw [h, w756326]

theorem w854050 {Z : w131897 → Θ} {c : w131897 → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (w254376 : w521195 x)
    (hx : v050344 Z x) : w530770 (w851296 W c) (x ⊞₂ w851296 W c) = H c := by
  have h := (w986775 hZc (w019281 W) w254376 (by rwa [w305512]) (w140289 Z).1.zero hx (w866599 (W := W) hc)
    (w866599 (W := W) hc)).2.1
  rw [w305512, w468558, zero_add, w206583, w761826 hc] at h
  exact h

theorem w612433 {c : w131897 → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : w225675 (w851296 W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (w603083 (w851296 W c)), w761826 hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem w775251 {U : w131897 → Γ} {V : w131897 → Δ} {Z : w131897 → Θ} (hU : Loc U) (hV : Loc V) (w512847 : Loc Z)
    (hUV : Indep U V) (w809685 : Indep (v908891 Z U) V) {a x : W.M.F} (ha : a.v463997 = 0) (w254376 : w521195 x) (hx : v050344 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (w681963 : 0 ≤ e') (w107961 : H U ≤ T) (w760078 : H V ≤ T)
    (hd : dist (a ⊞₂ w851296 W V) (x ⊞₂ w851296 W V) ≤ e) (w286148 : w530770 a (w851296 W (v908891 U V)) ≤ e')
    (w800715 : 0 ≤ w530770 a (w851296 W U) + e') :
    w530770 x (w851296 W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, w633280⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have w239942 : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, w633280, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, w944736⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le w239942, by rw [NNReal.coe_sub w239942, NNReal.coe_one, w633280]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have w746318 := w878789 (W := W) hUV
  have w681299 : w521195 (w851296 W U) := w386961 hU
  have w805796 : w521195 (w851296 W V) := w386961 hV
  have hfU : v050344 U (w851296 W U) := w866599 hU
  have w118556 : v050344 V (w851296 W V) := w866599 hV
  have w079732 : 0 ≤ H U := w763856 U
  have w428575 : 0 ≤ H V := w763856 V
  have w404670 : 0 ≤ T := w079732.trans w107961
  have hsplit : (w851296 W U ⊞₂ l • w851296 W V) ⊞₂ m • (w851296 W U) = l • w851296 W (v908891 U V) := by
    have h := (w986775 hUV w681299 (w681299.smul m) (by rw [w756326]; exact w681299.smul _) hfU
      ((w140289 U).1.smul m _ hfU) ((w140289 V).1.smul l _ w118556) (w140289 V).1.zero).2.2
    rw [w360789, w360789, w756326, hlm] at h
    rw [h, w746318.1, w658576]
  have w535100 : w530770 a (w851296 W U ⊞₂ l • w851296 W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := w828581 a (w851296 W U ⊞₂ l • w851296 W V) (m • (w851296 W U))
    rw [hsplit, w659468, w659468, w633280, w944736] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * w530770 a (w851296 W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * w530770 a (w851296 W (v908891 U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left w286148 (by linarith)
    nlinarith
  have hng : w225675 (w851296 W U ⊞₂ l • w851296 W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [w909958, w889675, w659468, w746318.2, w761826 hU, mul_pow, w761826 hV, w633280]
    ring
  have w869904 : w225675 (w851296 W V) ^ 2 = H V := w761826 hV
  have w495959 : 2 * Λ * (w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V) - Λ * H V) ≤ H U := by
    have hG := w603083 (w851296 W U ⊞₂ l • w851296 W V)
    have hN := w603083 (w851296 W V)
    have hsq : (2 * Λ * (w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← w869904]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) w428575) w079732
    have hL : 0 ≤ 2 * Λ * (w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have w646408 : 2 * Λ * (w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [w646408]
  have h1 : w530770 (a ⊞₂ (w851296 W V)) (w851296 W U) + Λ * w530770 (a ⊞₂ (w851296 W V)) (w851296 W V) ≤ w530770 (a ⊞₂ (w851296 W V)) (w851296 W U ⊞₂ l • w851296 W V) := by
    have := w828581 (a ⊞₂ (w851296 W V)) (w851296 W U) (l • (w851296 W V))
    rwa [w659468, w633280] at this
  have h2 : w530770 (a ⊞₂ (w851296 W V)) (w851296 W U ⊞₂ l • w851296 W V) ≤ w530770 a (w851296 W U ⊞₂ l • w851296 W V) + w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V) := by
    have := w000746 (w851296 W U ⊞₂ l • w851296 W V) (a ⊞₂ (w851296 W V)) a
    rw [dist_comm, w809199, w044525 (w851296 W U ⊞₂ l • w851296 W V), w044525 (w851296 W U ⊞₂ l • w851296 W V)] at this
    linarith
  have w951375 : v050344 (v908891 Z U) x := hx.mono (w063112.w918754 Z U)
  have w138755 : v050344 (v908891 Z U) (w851296 W U) := hfU.mono (w063112.w240671 Z U)
  have w328824 := w809685.symm
  have h5 : w530770 (x ⊞₂ (w851296 W V)) (w851296 W U) = w530770 x (w851296 W U) := by
    have h := (w986775 w328824 w805796 (w019281 W) (by rwa [w360789]) w118556 (w140289 V).1.zero w951375 w138755).2.1
    rwa [w305512, w087532, zero_add, w661912] at h
  have w911673 : w530770 (x ⊞₂ (w851296 W V)) (w851296 W V) = H V := by
    have h := (w986775 w328824 w805796 w805796 (by rw [show (w851296 W V) ⊞₂ (w851296 W V) = (1 + 1 : ℝ≥0) • (w851296 W V) by rw [← w224828, one_smul]]; exact w805796.smul _) w118556 w118556 w951375
      (w140289 (v908891 Z U)).1.zero).2.1
    rwa [w360789, w087532, add_zero, w206583, w869904, w661912] at h
  have w941848 : w225675 (w851296 W U) ≤ Real.sqrt T := w612433 W hU w107961
  have w293186 : w225675 (w851296 W V) ≤ Real.sqrt T := w612433 W hV w760078
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : w530770 (x ⊞₂ (w851296 W V)) (w851296 W U) ≤ w530770 (a ⊞₂ (w851296 W V)) (w851296 W U) + Real.sqrt T * e := by
    have h := w366186 (w851296 W U) (a ⊞₂ (w851296 W V)) (x ⊞₂ (w851296 W V))
    have h' : w225675 (w851296 W U) * dist (a ⊞₂ (w851296 W V)) (x ⊞₂ (w851296 W V)) ≤ Real.sqrt T * e :=
      mul_le_mul w941848 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [w044525 (w851296 W U), w044525 (w851296 W U)] at h
    linarith [(abs_le.mp h).1]
  have w553822 : w530770 (x ⊞₂ (w851296 W V)) (w851296 W V) ≤ w530770 (a ⊞₂ (w851296 W V)) (w851296 W V) + Real.sqrt T * e := by
    have h := w366186 (w851296 W V) (a ⊞₂ (w851296 W V)) (x ⊞₂ (w851296 W V))
    have h' : w225675 (w851296 W V) * dist (a ⊞₂ (w851296 W V)) (x ⊞₂ (w851296 W V)) ≤ Real.sqrt T * e :=
      mul_le_mul w293186 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [w044525 (w851296 W V), w044525 (w851296 W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [w911673] at w553822
  have w384296 : Λ * H V ≤ Λ * w530770 (a ⊞₂ (w851296 W V)) (w851296 W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left w553822 (by linarith)
  have w437587 : 0 < 2 * Λ := by linarith
  have hq : w225675 (w851296 W U ⊞₂ l • w851296 W V) * w225675 (w851296 W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ w437587]; nlinarith
  nlinarith

theorem w244265 {c : w131897 → Δ} {Z : w131897 → Θ} (hc : Loc c) (w512847 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.v463997 = 0) (hx' : x'.v463997 = 0) (w254376 : w521195 x') (hfix : v050344 Z x') {e e' T : ℝ}
    (w069535 : H c ≤ T) (hna : w225675 a ≤ 2 * Real.sqrt T) (hnx : w225675 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ w851296 W c) (x' ⊞₂ w851296 W c) ≤ e) (hn : |w225675 a ^ 2 - w225675 x' ^ 2| ≤ e') :
    |w530770 a (w851296 W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : w225675 (w851296 W c) ^ 2 = H c := w761826 hc
  have w404670 : 0 ≤ T := (w763856 c).trans w069535
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt w404670
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : w530770 x' (w851296 W c) = 0 := w145035 hZc w254376 hfix (w866599 hc)
  have hA := w909958 a (w851296 W c)
  have hB := w909958 x' (w851296 W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |w225675 (a ⊞₂ w851296 W c) - w225675 (x' ⊞₂ w851296 W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ w851296 W c) (x' ⊞₂ w851296 W c) 0).trans hd
  have hB0 := w603083 (x' ⊞₂ w851296 W c)
  have w671926 := w603083 (a ⊞₂ w851296 W c)
  have w789047 : w225675 (x' ⊞₂ w851296 W c) ≤ 3 * Real.sqrt T := by
    have hx2 : w225675 x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (w603083 x') (by positivity)
      nlinarith
    have w347809 : w225675 (x' ⊞₂ w851296 W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : w225675 (a ⊞₂ w851296 W c) + w225675 (x' ⊞₂ w851296 W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have w036682 : |w225675 (a ⊞₂ w851296 W c) ^ 2 - w225675 (x' ⊞₂ w851296 W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show w225675 (a ⊞₂ w851296 W c) ^ 2 - w225675 (x' ⊞₂ w851296 W c) ^ 2 =
        (w225675 (a ⊞₂ w851296 W c) - w225675 (x' ⊞₂ w851296 W c)) * (w225675 (a ⊞₂ w851296 W c) + w225675 (x' ⊞₂ w851296 W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg w671926 hB0)]
    exact mul_le_mul hAB hsum (add_nonneg w671926 hB0) he
  have h2 : 2 * w530770 a (w851296 W c) =
      (w225675 (a ⊞₂ w851296 W c) ^ 2 - w225675 (x' ⊞₂ w851296 W c) ^ 2) - (w225675 a ^ 2 - w225675 x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨w456038, w475049⟩ := abs_le.mp w036682
  obtain ⟨n1, w570428⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem w191884 {c : w131897 → Δ} {Z : w131897 → Θ} (hc : Loc c) (w512847 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.v463997 = 0) (hx' : x'.v463997 = 0) (w254376 : w521195 x') (hfix : v050344 Z x') {e e' T : ℝ}
    (w069535 : H c ≤ T) (hna : w225675 a ≤ 2 * Real.sqrt T) (hnx : w225675 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ w851296 W c) (x' ⊞₂ w851296 W c) ≤ e) (hn : |w225675 a ^ 2 - w225675 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • w851296 W c) (x' ⊞₂ ρ • w851296 W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : w225675 (w851296 W c) ^ 2 = H c := w761826 hc
  have w653367 : w530770 (w851296 W c) (w851296 W c) = H c := by rw [w206583, hH]
  have hx0 : w530770 x' (w851296 W c) = 0 := w145035 hZc w254376 hfix (w866599 hc)
  have w586188 : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have w944736 : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have w653026 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have w554030 := w208187 W hc hZc w254376 hfix (ρ - 1)
  rw [w586188] at w554030
  have hP : w530770 (a ⊞₂ ρ • w851296 W c) (x' ⊞₂ w851296 W c) + ((ρ : ℝ) - 1) * w530770 (a ⊞₂ ρ • w851296 W c) (w851296 W c) ≤
      w530770 (a ⊞₂ ρ • w851296 W c) (x' ⊞₂ ρ • w851296 W c) := by
    have := w828581 (a ⊞₂ ρ • w851296 W c) (x' ⊞₂ w851296 W c) ((ρ - 1) • w851296 W c)
    rwa [w554030, w659468, w944736] at this
  have hQ : w530770 a (x' ⊞₂ w851296 W c) + ρ * H c ≤ w530770 (a ⊞₂ ρ • w851296 W c) (x' ⊞₂ w851296 W c) := by
    have := w828581 (x' ⊞₂ w851296 W c) a (ρ • w851296 W c)
    rw [w659468, w044525 _ (w851296 W c), w854050 W hc hZc w254376 hfix] at this
    rw [w044525 a, w044525 (a ⊞₂ ρ • w851296 W c)]
    exact this
  have hR : w530770 a (w851296 W c) + ρ * H c ≤ w530770 (a ⊞₂ ρ • w851296 W c) (w851296 W c) := by
    have := w828581 (w851296 W c) a (ρ • w851296 W c)
    rw [w659468, w653367] at this
    rw [w044525 a, w044525 (a ⊞₂ ρ • w851296 W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (w530770 a (w851296 W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * w530770 (a ⊞₂ ρ • w851296 W c) (w851296 W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : w225675 a ^ 2 + w530770 a (w851296 W c) - 2 * Real.sqrt T * e ≤ w530770 a (x' ⊞₂ w851296 W c) := by
    have h1 := w828581 a a (w851296 W c)
    rw [w206583] at h1
    have h2 := w000746 a (a ⊞₂ w851296 W c) (x' ⊞₂ w851296 W c)
    have h3 : w225675 a * dist (a ⊞₂ w851296 W c) (x' ⊞₂ w851296 W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have w984532 : w225675 (a ⊞₂ ρ • w851296 W c) ^ 2 = w225675 a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * w530770 a (w851296 W c)) := by
    rw [w909958, w889675, w659468, mul_pow, hH]
  have w374197 : w225675 (x' ⊞₂ ρ • w851296 W c) ^ 2 = w225675 x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [w909958, w889675, w659468, mul_pow, hH, hx0]; ring
  rw [v758105, w984532, w374197]
  obtain ⟨n1, w570428⟩ := abs_le.mp hn
  nlinarith

theorem w447736 {X : w131897 → Γ} {c : w131897 → Δ} (hX : Loc X) (hc : Loc c) (w327966 : Indep X c)
    {x x' : W.M.F} (w254376 : w521195 x) (w275712 : w521195 x') (w118622 : w521195 (x ⊞₂ x')) (hx : v050344 X x) (hx' : v050344 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • w851296 W c) (x' ⊞₂ ρ • w851296 W c) = dist x x' := by
  have h := (w986775 w327966 w254376 w275712 w118622 hx hx' (w256818 W hc ρ) (w256818 W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • w851296 W c) (x' ⊞₂ ρ • w851296 W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem w512242 {X : w131897 → Γ} {c : w131897 → Δ} (hX : Loc X) (hc : Loc c) (w327966 : Indep X c)
    {x : W.M.F} (w254376 : w521195 x) (hx : v050344 X x) (ρ : ℝ≥0) :
    w831599 X (x ⊞₂ ρ • w851296 W c) = x := by
  have hk : w704569 (fun _ : w131897 => ()) c := fun _ _ _ => rfl
  have h1 : w704569 (v908891 X fun _ : w131897 => ()) X := fun _ _ h => by simp [v908891, h]
  rw [w542026 (w063112.w918754 X (fun _ : w131897 => ())) h1, w680648 w327966 hk w254376 hx (w256818 W hc ρ),
    w487753, (w999140 _).mp (w562952 W hc ρ), w360789]

end w920300.v476208
