module

public import P.M37047

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413

theorem w000142 {α β L t δ ρ : ℝ} (hL : 0 < L) (hs : L ≤ α + β) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) :
    δ ≤ ρ + (L / (4 * ρ) + 1 / 2) * (α + β - L) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, α + β = L + ξ := ⟨α + β - L, by ring⟩
  have w218222 : 0 ≤ ξ := by linarith
  have hα : α = t * (L + ξ) := by rw [← hξ, ht]
  have hβ : β = (1 - t) * (L + ξ) := by linarith
  have h1 : (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2 = t * (1 - t) * (ξ * (2 * L + ξ)) := by
    rw [hα, hβ]; ring
  have h2 : t * (1 - t) * (ξ * (2 * L + ξ)) ≤ 1 / 4 * (ξ * (2 * L + ξ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t - 1 / 2)]) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, L / (4 * ρ) = k := ⟨_, rfl⟩
  have w532320 : 0 ≤ k := hk ▸ by positivity
  have w615223 : L = 4 * ρ * k := by rw [← hk]; field_simp
  rw [hk, hξ, add_sub_cancel_left]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3 : (ρ + (k + 1 / 2) * ξ) ^ 2 =
      1 / 4 * (ξ * (2 * L + ξ)) + (ρ ^ 2 + ρ * ξ + (k ^ 2 + k) * ξ ^ 2) := by rw [w615223]; ring
  have h4 : 0 ≤ ρ ^ 2 + ρ * ξ + (k ^ 2 + k) * ξ ^ 2 := by positivity
  linarith

theorem w808838 {α β L t δ ρ a M c lam η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hs : L ≤ α + β)
    (w846707 : 0 ≤ t) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) (ha : M + c / L - η ≤ a) (hc : 0 ≤ c)
    (hη : 0 ≤ η) (w605702 : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    M * L + t * c - (η * L + lam * ρ) + lam * δ ≤ α * a + β * M := by
  have h1 := mul_le_mul_of_nonneg_left (w000142 hL hs ht hρ hδ) w605702
  have h2 := mul_le_mul_of_nonneg_left ha hα
  have h3 : t * c ≤ α * (c / L) := by
    have : t * L ≤ α := (mul_le_mul_of_nonneg_left hs w846707).trans_eq ht
    calc t * c = t * L * (c / L) := by field_simp
      _ ≤ α * (c / L) := mul_le_mul_of_nonneg_right this (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hs)
  have h5 := mul_nonneg hη hβ
  linarith

theorem w810105 {α β L : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L) (hs : L ≤ α + β) :
    ∃ t : Set.Icc (0 : ℝ) 1, t * (α + β) = α := by
  have h : 0 < α + β := hL.trans_le hs
  exact ⟨⟨α / (α + β), by positivity, (div_le_one h).2 (by linarith)⟩, div_mul_cancel₀ _ h.ne'⟩

theorem w149267 {P : Type} (F : v412880 P) (k w x : P) (pt : Set.Icc (0 : ℝ) 1 → P) {L ρ a M c lam η : ℝ}
    (hL : 0 < L) (hkx : F.d k x = L) (w167635 : ∀ t, F.d k (pt t) = t * L ∧ F.d (pt t) x = (1 - t) * L) (hρ : 0 < ρ)
    (ha : M + c / L - η ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (w605702 : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      M * L + t * c - (η * L + lam * ρ) + lam * F.d w (pt t) ≤ F.d k w * a + F.d w x * M := by
  have hs : L ≤ F.d k w + F.d w x := hkx ▸ F.w707229 k w x
  obtain ⟨t, ht⟩ := w810105 (F.w147118 k w) (F.w147118 w x) hL hs
  have w621878 := F.v990159 t.2 (hkx ▸ (w167635 t).1) (hkx ▸ (w167635 t).2) w
  rw [hkx, F.v866139 (pt t), F.v866139 x] at w621878
  exact ⟨t, w808838 (F.w147118 k w) (F.w147118 w x) hL hs t.2.1 ht hρ w621878 ha hc hη w605702 hM⟩

theorem w731965 {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → ∃ d : ℕ, 0 < d ∧
    Real.log m + s - η ≤ Real.log d ∧ Real.log d ≤ Real.log m + s := by
  have hlt : Real.exp (-η) < 1 := (Real.exp_lt_exp.2 (neg_lt_zero.2 hη)).trans_eq Real.exp_zero
  have w000881 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (1 - Real.exp (-η)))
  filter_upwards [w000881, eventually_gt_atTop 0] with m hm hm0 s hs
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hx : (m : ℝ) ≤ m * Real.exp s := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hs)
  have hd : 0 < ⌊m * Real.exp s⌋₊ := Nat.floor_pos.2 (hm1.trans hx)
  have w463900 : Real.log (m * Real.exp s) = Real.log m + s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  refine ⟨_, hd, ?_, w463900 ▸ Real.log_le_log (by exact_mod_cast hd) (Nat.floor_le (by positivity))⟩
  rw [← w463900, sub_eq_add_neg, ← Real.log_exp (-η), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 := (div_le_iff₀ (sub_pos.2 hlt)).1 (hm.trans hx)
  linarith [Nat.lt_floor_add_one (m * Real.exp s)]

end w357961.v174784.w283413
