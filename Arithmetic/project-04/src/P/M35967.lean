module
public import P.M40513

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

def w975791 (g : ℕ) : ℕ := g * (g + 1) / 2

def w600253 (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def w586235 (g : ℕ) : ℕ := 2 * (w975791 g + 1).factorial * (w975791 g + 1) * 2 ^ (w975791 g + 1)

def w019719 (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * w586235 g

def w945527 (g : ℕ) : ℕ := 2 * w019719 g (w600253 g)

def w168131 (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖w844450 s M τ (fun j => (v j : ℝ) / M) 0 -
          w223043 s (fun j => (v j : ℝ) / M) * w745677 τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖w745677 τ 0 fun j => (v j : ℝ) / M‖

def w327296 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖w745677 τ 0 u‖ / 2 ≤ ‖w844450 0 M τ u fun j => (b j : ℂ)‖

def w396858 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, w168131 g' c (1 / w586235 g') M ∧ w327296 g' c M

theorem w149763.v034485 {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w149763 c τ) :
    w149763 c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem w168131.mono {g M : ℕ} {c δ δ' : ℝ} (h : w168131 g c δ M) (hδ : δ ≤ δ') :
    w168131 g c δ' M := by
  intro τ hτ v w573381 s hs
  refine (h τ hτ v w573381 s hs).trans ?_
  gcongr

theorem w396858.mono {g g' M : ℕ} {c c' : ℝ} (h : w396858 g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    w396858 g' c' M := by
  intro g'' w988809
  obtain ⟨h₁, h₂⟩ := h g'' (w988809.trans hg)
  exact ⟨fun τ hτ => h₁ τ (w149763.v034485 hc hτ), fun τ hτ => h₂ τ (w149763.v034485 hc hτ)⟩

theorem w899859 (g : ℕ) : 2 ≤ w586235 g := by
  unfold w586235
  have h₁ := (w975791 g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (w975791 g + 1) := by positivity
  have h₃ : 0 < w975791 g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem w509035 (g : ℕ) : Fintype.card (Option (w574215 g)) = w975791 g + 1 := by
  rw [Fintype.card_option, w975791, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem w655436 (g : ℕ) : 0 < w600253 g := by
  unfold w600253
  positivity

theorem w485203 {g g' : ℕ} (h : g' ≤ g) : w600253 g' ≤ w600253 g := by
  unfold w600253
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem w361145 {g g' : ℕ} (h : g' ≤ g) : w586235 g' ≤ w586235 g := by
  have hs : w975791 g' + 1 ≤ w975791 g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold w586235
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end w439130.w611278
