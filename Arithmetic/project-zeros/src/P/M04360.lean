module
public import P.M24467
public import P.M34272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w556070

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v193216

theorem w186290 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {r r' o o' : ℝ}
    (h : v477383.w790130 y r o) (hr : r ≤ r') (ho : o ≤ o') : v477383.w790130 y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, w032032.mono hu hr, hd.trans ho⟩

theorem w421992 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, w889322 w (Γ α)} {r o : ℝ} (h : ∀ α, v477383.w790130 (F α) r o) :
    v477383.w790130 (w889322.v361912 F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have w111153 : ∀ α, w369767 fun ω => X ω α := fun α => ((w834876 (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, w032032 u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (w111153 α)
  obtain ⟨u, hu, hd⟩ := w920300.w098372.w787314 _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem w787304 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : v477383.w790130 y r o) (hp : v477383.w790130 (w889322.w780036 (w := w) (Γ := Γ) 1) r' o') :
    v477383.w790130 (v477383.w062687 ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have w836134 : dist u' (w851296 w.A.tow058570 fun o => id (X o)) ≤ o' := by
    have : (w889322.w780036 (w := w) (Γ := Γ) 1).Y X = w851296 w.A.tow058570 X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • w851296 w.A.tow058570 fun o => id (X o)) ≤ ρ * o' := by
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left w836134 ρ.2
  exact (w903466.w933315 _ _ _ _).trans (add_le_add hd h1)

theorem w817866 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    (hinj : Function.Injective (w877402 𝓔 N)) {w223642 : ℝ} (h1 : 1 ≤ w223642)
    (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (w873795 : κ * (m + 1) * Real.log (3 * w223642) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    v477383.w790130 (w889322.w780036 (w := w) (Γ := w799124 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 (Z := X) hX.1 hσ hδ hδ₁
    ((w331165.w321104 hinj h1 hR X hX).trans w873795)
  refine ⟨y, hy.range, ?_⟩
  have : (w889322.w780036 (w := w) (Γ := w799124 𝓔 N) 1).Y X = w851296 w.A.tow058570 X := one_smul _ _
  rw [this]
  exact w590547


set_option maxHeartbeats 800000 in
theorem w951082 {w : w883580.w178017} {sc : w816080} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (w316566 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (w394628 : (m : ℝ) ≤ Θ) (w263410 : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (w641282 : (C : ℝ) ≤ Θ)
    (w114279 : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (w587115 : Real.log N ≤ Θ)
    {𝓔 : Finset (w536022 κ m → ℤ)} (hinj : Function.Injective (w877402 𝓔 N))
    (w240261 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : v617641, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : v617641) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        v477383.w790130 (v477383.w062687 (ρ' : ℝ≥0) id (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    v477383.w790130 (w889322.w780036 (w := w) (Γ := w799124 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w821773 : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have w169478 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have w153385 : (1 : ℝ) ≤ κ := by exact_mod_cast w169478
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w428159 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le w153385 hm1
  have w186227 : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have w665134 : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ w186227) (one_le_pow₀ w428159)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have w595136 : (0 : ℝ) < N := by linarith
  have w154330 : Real.log sc.T ≤ Θ := (Real.log_le_log w404670 w665134).trans w587115
  have w268732 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos w423507
  have w609656 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
  obtain ⟨w223642, w279686⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← w279686] at w240261
  have w906346 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ w821773
  have w349738 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ w428159
  have w674938 : 1 ≤ w223642 := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [w279686]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this w906346) w349738
  have w480247 : Real.log (3 * w223642) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * w223642) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [w279686, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have w694113 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul w394628 (Real.log_le_log (by linarith) w641282) (Real.log_nonneg w821773) w423507.le
    have w033666 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow w423507, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul w641282 this (Real.log_nonneg w428159) w423507.le
    rw [e1]; nlinarith
  obtain ⟨σ, w978826⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have w732630 : 0 < σ := by rw [w978826]; positivity
  have hσ : 1 ≤ σ := by rw [w978826]; nlinarith
  have w873795 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ σ ^ 2 := by
    have w308160 : 0 ≤ Real.log (3 * w223642) := Real.log_nonneg (by linarith)
    have w456038 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul w263410 (by linarith) (by positivity) (by positivity)
    have w475049 : Real.log (3 * w223642) ≤ 3 * Θ ^ 2 := by
      have w087246 : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left w268732 (by positivity)
      have w105579 : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have w303567 : (κ : ℝ) * (m + 1) * Real.log (3 * w223642) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul w456038 w475049 w308160 (by positivity)
    have w824431 : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have w087246 : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have w105579 : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have w358612 : σ ^ 2 = 4 * Θ ^ 4 := by rw [w978826]; ring
      have w862949 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, w930953⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [w930953]; positivity
  have hδ₁ : δ ≤ 1 := by rw [w930953]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div w732630.ne' hδ.ne', w930953, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [w978826, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, w154330]
  have w262360 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [w978826]; ring
  have w671926 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have w099861 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have w619423 : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have w510653 : 0 ≤ δ := hδ.le
  have w431676 : ∀ v : v617641, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := w920300.w098372.w214624 (w := w) hinj w674938 w240261 v (w364621 v) hσ w873795 hδ hδ₁
    have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
    have w990341 : (0 : ℝ) ≤ ((w364621 v : ℝ≥0) : ℝ) := (w364621 v).2
    refine w186290 h ?_ ?_
    · have w475049 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul w394628 hA w671926 w423507.le
      have w303567 : ((w364621 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul w351557 w475049 (by positivity) (by norm_num)
      nlinarith
    · have w456038 : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right w394628 w510653
      have : ((w364621 v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul w351557 w456038 (by positivity) (by norm_num)
      linarith
  have w193870 : v477383.w790130 (w889322.w780036 (w := w) (Γ := w799124 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    w186290 (w817866 (w := w) hinj w674938 w240261 hσ w873795 hδ hδ₁) hA le_rfl
  have w066602 : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← w930953]
  have w472762 : 0 < Θ ^ 4 := pow_pos w423507 4
  refine ⟨fun v => w186290 (w431676 v) (by linarith) (by nlinarith), fun v ρ' w694965 => ?_,
    w186290 w193870 (by nlinarith [pow_pos w423507 3]) w066602⟩
  have h := w787304 (ρ' : ℝ≥0) (w431676 v) w193870
  have w401770 : (0 : ℝ) ≤ ρ' := by positivity
  refine w186290 h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right w694965 (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right w694965 w510653
    linarith

end w920300.w556070
