import P.M56347

section

noncomputable section

namespace w403962.w487073


section Helpers

variable {γ Φ B : Type} {s : ℕ} {F : Type} [Field F]

private theorem w880787 (𝓜 : w759676.w972680 γ s Φ B) (w : AbsoluteValue F ℝ) {v : Φ → F}
    (w573381 : ∀ g, v g * v (𝓜.inv g) = 1) (g : Φ) : w (v (𝓜.inv g)) = (w (v g))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, w573381 g, map_one])

private theorem w950840 (𝓜 : w759676.w972680 γ s Φ B) (w : AbsoluteValue F ℝ) {v : Φ → F}
    (w573381 : ∀ g, v g * v (𝓜.inv g) = 1) (g : Φ) : 0 < w (v g) :=
  w.pos_iff.2 (left_ne_zero_of_mul_eq_one (w573381 g))

private theorem w233387 (𝓜 : w759676.w972680 γ s Φ B) (w : AbsoluteValue F ℝ) {v : Φ →
    F} {f : Φ}
    (w573381 : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v f)) : 1 ≤ w (v f) := by
  have h := hf (𝓜.inv f)
  rw [w880787 𝓜 w w573381] at h
  by_contra! hlt
  exact h.not_gt (hlt.trans (one_lt_inv₀ (w950840 𝓜 w w573381 f) |>.2 hlt))

namespace w241067

private theorem w289130 (𝓜 : w759676.w972680 γ s Φ B) (κ : w241067 Φ B s) (l D : ℕ)
    (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (w573381 : ∀ g, v g * v (𝓜.inv g) = 1) :
    Real.log (w (κ.w464261 𝓜 l D v u)) = l * Real.log (w (v (𝓜.w353116 κ.frame))) +
      D * Real.log (w (v κ.top)) + κ.N * -Real.log (w (u κ.side : F)) := by
  have ha := w950840 𝓜 w w573381 (𝓜.w353116 κ.frame)
  have hb := w950840 𝓜 w w573381 κ.top
  have hc : 0 < w (u κ.side : F) := w.pos_iff.2 (Units.ne_zero _)
  simp only [w464261, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_mul,
    map_pow, map_inv₀]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]

private theorem w844570 (𝓜 : w759676.w972680 γ s Φ B) (κ : w241067 Φ B s)
    (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (w573381 : ∀ g, v g * v (𝓜.inv g) = 1)
    (hf : ∀ g, w (v g) ≤ w (v κ.top)) (hu : w (u κ.side : F) ≤ 1)
    (h₁ : ∀ i, w (v (𝓜.fr κ.frame i)) * w (u κ.side : F) ^ (-κ.e i) ≤ 1)
    (h₂ : ∀ i, w (u κ.side : F) ^ (κ.e i + κ.ε) ≤ w (v (𝓜.fr κ.frame i))) :
    ∀ i, w (κ.w719260 𝓜 v u i) ≤ 1 := by
  have hpos := w950840 𝓜 w w573381
  rintro ((_ | g) | (_ | i) | i) <;>
    simp only [w719260, Sum.elim_inl, Sum.elim_inr, Option.elim, one_mul, map_mul,
      Units.val_zpow_eq_zpow_val, map_zpow₀, w880787 𝓜 w w573381]
  · exact inv_le_one_of_one_le₀ (w233387 𝓜 w w573381 hf)
  · rw [← div_eq_mul_inv, div_le_one (hpos _)]
    exact hf g
  · exact hu
  · exact h₁ i
  · rw [inv_mul_eq_div, div_le_one (hpos _)]
    exact h₂ i

end w241067

end Helpers

theorem w241067.w114088 (γ Φ B : Type) (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B)
    (l D c W A : ℕ)
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ)
    (j : Bool)
    (w573381 : ∀ g, v g * v (𝓜.inv g) = 1) (hf : ∀ g, w (v g) ≤ w (v f)) (hu : w (u j : F) ≤ 1) :
    (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
      ∃ κ : w241067 Φ B s, κ.v732368 l c W A ∧ (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧
        Real.log (w (κ.w464261 𝓜 l D v u)) ≤
          l * Real.log (w (v (𝓜.w353116 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
    ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : w241067 Φ B s, κ.v732368 l c W A ∧
      (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.w464261 𝓜 l D v u)) = l * Real.log (w (v (𝓜.w353116 β))) + D * Real.log (w (v f))) ∧
    (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
      (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) →
      ∃ κ : w241067 Φ B s, κ.v732368 l c W A ∧
      (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.w464261 𝓜 l D v u)) ≤
        l * (Real.log (w (v (𝓜.w353116 β))) + -Real.log (w (u j : F))) +
          (D + c + s) * Real.log (w (v f))) := by
  have hpos := w950840 𝓜 w w573381
  have w262360 : 0 ≤ Real.log (w (v f)) := Real.log_nonneg (w233387 𝓜 w w573381 hf)
  have habs : ∀ g, |Real.log (w (v g))| ≤ Real.log (w (v f)) := fun g => by
    refine abs_le.2 ⟨?_, Real.log_le_log (hpos g) (hf g)⟩
    have h := Real.log_le_log (hpos _) (hf (𝓜.inv g))
    rw [w880787 𝓜 w w573381, Real.log_inv] at h
    linarith
  have hρ : 0 < w (u j : F) := w.pos_iff.2 (Units.ne_zero _)
  have w463508 : (∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : w241067 Φ B s, κ.v732368 l c W A ∧
      (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧
      Real.log (w (κ.w464261 𝓜 l D v u)) = l * Real.log (w (v (𝓜.w353116 β))) + D * Real.log (w (v f)) := by
    intro hξ
    refine ⟨⟨β, f, j, 0, 0, 0⟩, ⟨fun i => by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      w241067.w844570 𝓜 _ w v u w573381 hf hu (fun i => by simp [hξ])
        (fun i => by simp [hξ]), ?_⟩
    rw [w241067.w289130 𝓜 _ l D w v u w573381]
    simp
  refine ⟨fun w653026 hA => ?_, w463508, fun w653026 hA he => ?_⟩
  · have w740422 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ w653026)
    set lam := -Real.log (w (u j : F))
    let e : Fin s → ℤ := fun i => ⌊-Real.log (w (v (𝓜.fr β i))) / lam⌋
    refine ⟨⟨β, f, j, e, 1, W⟩, ⟨fun i => ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩,
      w241067.w844570 𝓜 _ w v u w573381 hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · have hx := abs_le.1 (habs (𝓜.fr β i))
      have hlo : -(A : ℤ) ≤ e i := by
        refine Int.le_floor.2 ?_
        rw [le_div_iff₀ w740422]
        push_cast
        linarith
      have hhi : (e i : ℝ) ≤ A := by
        refine (Int.floor_le _).trans ?_
        rw [div_le_iff₀ w740422]
        linarith
      change (e i).natAbs ≤ A
      have : e i ≤ A := by exact_mod_cast hhi
      omega
    · change w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      have h1 := (le_div_iff₀ w740422).1 (Int.floor_le (-Real.log (w (v (𝓜.fr β i))) / lam))
      have hp : 0 < w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) := mul_pos (hpos _) (zpow_pos hρ _)
      rw [← Real.log_nonpos_iff hp.le, Real.log_mul (hpos _).ne' (zpow_pos hρ _).ne',
        Real.log_zpow]
      push_cast
      linarith
    · change w (u j : F) ^ (e i + 1) ≤ w (v (𝓜.fr β i))
      have h1 := (div_lt_iff₀ w740422).1
        (Int.lt_floor_add_one (-Real.log (w (v (𝓜.fr β i))) / lam))
      rw [← Real.log_le_log_iff (zpow_pos hρ _) (hpos _), Real.log_zpow]
      push_cast
      linarith
    · exact (w241067.w289130 𝓜 _ l D w v u w573381).le
  · have w740422 : 0 < -Real.log (w (u j : F)) := neg_pos.2 (Real.log_neg hρ w653026)
    choose e he using he
    by_cases h0 : e = 0
    · obtain ⟨κ, hadm, w102971, w169087⟩ := w463508 fun i => by simp [he, h0]
      refine ⟨κ, hadm, w102971, w169087.trans_le ?_⟩
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) w740422.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (c + s)) w262360
      push_cast at this ⊢
      linarith
    have w429416 : ∀ i, ((e i).natAbs : ℝ) * -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := fun i => by
      have h := habs (𝓜.fr β i)
      rw [he, Real.log_zpow, abs_mul, abs_of_neg (Real.log_neg hρ w653026)] at h
      rw [Nat.cast_natAbs]
      simpa using h
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
    have w552440 : -Real.log (w (u j : F)) ≤ Real.log (w (v f)) := by
      have h1 : (1 : ℝ) ≤ (e i₀).natAbs := by exact_mod_cast Int.natAbs_pos.2 hi₀
      exact (le_mul_of_one_le_left w740422.le h1).trans (w429416 i₀)
    refine ⟨⟨β, f, j, e, 0, min (l + c + ∑ i, (e i).natAbs) W⟩,
      ⟨fun i => ?_, Or.inr (Or.inl ⟨h0, rfl, rfl⟩)⟩,
      w241067.w844570 𝓜 _ w v u w573381 hf hu (fun i => ?_) (fun i => ?_), ?_⟩
    · exact_mod_cast le_of_mul_le_mul_right ((w429416 i).trans hA) w740422
    · change w (v (𝓜.fr β i)) * w (u j : F) ^ (-e i) ≤ 1
      rw [he, ← zpow_add₀ hρ.ne', add_neg_cancel, zpow_zero]
    · change w (u j : F) ^ (e i + 0) ≤ w (v (𝓜.fr β i))
      rw [he, add_zero]
    · rw [w241067.w289130 𝓜 _ l D w v u w573381]
      change l * Real.log (w (v (𝓜.w353116 β))) + D * Real.log (w (v f)) +
          ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) * -Real.log (w (u j : F)) ≤ _
      have hN : ((min (l + c + ∑ i, (e i).natAbs) W : ℕ) : ℝ) ≤
          l + c + ∑ i, ((e i).natAbs : ℝ) := by
        exact_mod_cast min_le_left _ _
      have hsum : (∑ i, ((e i).natAbs : ℝ)) * -Real.log (w (u j : F)) ≤
          s * Real.log (w (v f)) := by
        rw [Finset.sum_mul]
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w429416 i
      have h1 := mul_le_mul_of_nonneg_right hN w740422.le
      have h2 := mul_le_mul_of_nonneg_left w552440 (Nat.cast_nonneg (α := ℝ) c)
      push_cast at h1 ⊢
      linarith

end w403962.w487073
