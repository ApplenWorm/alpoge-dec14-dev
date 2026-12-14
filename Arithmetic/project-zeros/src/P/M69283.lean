module
public import P.M03453
public import P.M94936
public import P.M67785
public import P.M00916

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w280223

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098
open w357961.w080701.w063112

theorem w637204 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R o o' : ℝ}
    (h : w790130 y R o) (ho : o ≤ o') : w790130 y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem w842358 {sc : w816080} (hT : w648824.w841544 sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have w791868 : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) w791868 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem w533898 {sc : w816080} (hT : w648824.w841544 sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have w214327 : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  have hx2 := w842358 hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg w404670 _
  have w164070 : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have w739633 : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right w164070 hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [w214327]; linarith

theorem w929059 {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (w772902 : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right w772902 h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem w642099 {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (w772902 : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right w772902 h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem w475198 {ε e Λ κ w248003 E6 E8 t r₁ sq o w480636 m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : w248003 ≤ E8) (w911673 : E6 ≤ E8) (ht : 1 / t ≤ E8) (w957510 : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ w480636) (hm : 1 ≤ m) (w649509 : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + w248003 + 20 * (c * (sq * (o + w480636)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * w480636 +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have w715732 : 100 / t = 100 * (1 / t) := by ring
  have w456038 : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have w475049 : (20 * c) * (sq * w480636) ≤ (20 * c + 200) * (w480636 * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left w649509 hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have w303567 : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have w824431 : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right w957510 hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have w180622 : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * w480636 +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (w480636 * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have w651116 : ε + r₁ * e + r₁ * Λ * κ + w248003 + 20 * (c * (sq * (o + w480636)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + w248003 + (20 * c) * (sq * o) + (20 * c) * (sq * w480636) + 20 * E6 +
      100 * (1 / t) := by rw [w715732]; ring
  rw [w180622, w651116]
  linarith

theorem w137991 {w : w883580.w178017} {sc : w816080} (w890153 : w648824.w841544 sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' w397086 q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero w397086]
    [NeZero q₁'] (w313956 : (w021946 β r : ℝ) + 2 * r ≤ sc.T)
    (y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)) (Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le w961946 y Y ε) (hy : v974137 y S Λ e)
    (hS : Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (w397086 : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * (w397086 : ℝ) * sc.T ^ 4 ≤ q₁')
    (w463900 : Real.log (∏ _x : w386538 Φ β r, (q' : ℝ)) + Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : v617641)
    (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le w961946 (w803705 v q' y) (w803705 v w397086 Y) (ε + e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S + w648824.v670591 sc 5) := by
  have w401770 : (0 : ℝ) < (w288658 β r : ℝ) := by
    have : 0 < w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  have w653026 : (1 : ℝ) ≤ (w288658 β r : ℝ) := by
    have : 1 ≤ w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  have h1 := v477383.w196144 h (w288658 β r : ℝ≥0)
  have h2 := v477383.w171939 (w288658 β r : ℝ≥0) hy
  have h3 := v173046.w338911 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => w397086) w890153 v w573381 (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) w463900 hnm
  have h4 := v477383.w196144 h3 ((w288658 β r : ℝ≥0)⁻¹)
  unfold w803705
  refine v477383.w879698 h4 ?_
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (by linarith [w890153.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ w401770.ne', one_mul, one_mul, one_mul]
  have : ((w288658 β r : ℝ))⁻¹ * w648824.v670591 sc 5 ≤ w648824.v670591 sc 5 := by
    calc ((w288658 β r : ℝ))⁻¹ * w648824.v670591 sc 5 ≤ 1 * w648824.v670591 sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ w653026) w337467
      _ = w648824.v670591 sc 5 := one_mul _
  linarith

end w920300.w280223
