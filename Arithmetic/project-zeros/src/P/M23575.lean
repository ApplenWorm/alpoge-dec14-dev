module

public import P.M07945
import P.M30227
import P.M51302
import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem w296799 {G Λ w033050 w519982 : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : w033050 + w519982 ≤ 1 / 2) :
    w033050 + w519982 + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have w736210 : 0 < G := by linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have w150864 : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have w036586 : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right w150864 (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have w762077 : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right w036586 (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem w595755 {T G : ℝ} (hT : 1000 ≤ T) (w743664 : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have w404670 : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have w846707 : 0 < t := Real.rpow_pos_of_pos w404670 _
  have w828013 : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg w404670.le]
  have w754179 : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have w736210 : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) w404670 w743664
    _ = 9 / t ^ 3 := by rw [w828013]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ w846707]
      have w004267 : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right w004267 w846707.le]

theorem w867807 {sc : w816080} (w890153 : w648824.w841544 sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (w925897 : τ' ≤ sc.τ) (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : w889322 w (∀ α, ZMod (q α))} {w962839 w981868 : ℝ} (w448493 : v477383.v542217 ξ (sc.G ^ 4) (sc.G ^ 30) w962839)
    (hyR : v477383.v542217 y (sc.G ^ 4) (sc.G ^ 30) w981868)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {w033050 w519982 δ₀ : ℝ}
    (hε : w033050 + w519982 ≤ 1 / 2) (hξ : v359527.v922859 sc τ' ξ w558227 w033050) (hy : v359527.v922859 sc τ' y yp w519982)
    (hD : sc.ω.w953472 (1 / 8) fun P =>
      ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E → dist (w558227 P E) (yp P E) ≤ δ₀) :
    w623087 ξ y (δ₀ + w033050 + w519982 + 2 * w962839 + 2 * w981868 + w648824.v670591 sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.w487912.trans sc.w935568
  have w736210 : 0 < sc.G := by linarith
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have hτ1 : τ' ≤ 1 := by
    refine w925897.trans (le_trans sc.w840497 (pow_le_one₀ (div_nonneg sc.w126749.le w404670.le) ?_))
    rw [div_le_one w404670]
    exact sc.w174030.trans (by rw [div_le_iff₀ w404670]; nlinarith [sc.w487912])
  have w264725 := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (hξ X hX) (hy X hX)) hD
  have w418967 : sc.ω.w953472 (w033050 + w519982 + 1 / 8) fun P =>
      dist (w.A.w420401 P (ξ.Y X)) (w.A.w420401 P (y.Y X)) ≤ δ₀ + w033050 + w519982 := by
    refine v052466.w953472.mono sc.ω w264725 le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have w768970 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.w694196 P hP).2 _
    have w944736 : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := w944736 α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, w904687, w455779⟩ := w177933 (X := fun α o => X o α) hX hm
    have hpr : ∀ α, v780494 (fun o => (fun o α => E α o) o α ≠
        w398963 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (w455779 α).trans ?_
      have w190203 : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ w190203]
      have := w944736 α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) w904687 hpr
    have d2 := h2 (fun o α => E α o) w904687 hpr
    have d3 := h3 (fun o α => E α o) w904687
    have w484735 : dist ((w.core P).v133105 (w558227 P fun o α => E α o)) ((w.core P).v133105 (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).w188693.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.w420401 P (ξ.Y X)) ((w.core P).v133105 (w558227 P fun o α => E α o))
      ((w.core P).v133105 (yp P fun o α => E α o)) (w.A.w420401 P (y.Y X))
    rw [dist_comm ((w.core P).v133105 (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one w736210]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.w761885 (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (w448493 X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω w418967 (w296799 hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have w828013 : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) w890153.1
  have w032394 := w595755 w828013 sc.w935568
  have e : w648824.v670591 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have w089285 : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end w920300.v173046.w658928
