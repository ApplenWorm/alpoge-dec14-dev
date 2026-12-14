module
public import P.M19127

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w904492.w455130
variable {K : Type} [Field K] {M : w322504.{0} K}

def w484530 (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem w629905 (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ w484530 δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [w484530, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem w711437 (hδ : 0 < δ) : Monotone (w484530 δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem w035874 (a : ℝ) : |w484530 δ θ R a| ≤ R := by
  rw [w484530, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem w014367 (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem w226481 (hδ : 0 < δ) : w560912.w143928 (w484530 δ θ R) :=
  ⟨w711437 hδ, R, fun a => (w035874 a).trans (w014367 a)⟩

theorem w377625 (hδ : 0 < δ) : w560912.w143928 fun a => -w484530 δ θ R (-a) :=
  ⟨((w711437 hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (w035874 _).trans (w014367 a)⟩

theorem w621522 {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    w560912.comp (w484530 δ θ R) (w226481 hδ) n = w381057 R ((δ⁻¹ • n).v933416 θ) := by
  refine w560912.ext (funext fun a => ?_)
  have key b : a ≤ w484530 δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (w629905 hδ))
  simp [w560912.w900059, w381057, w560912.w722726, w560912.w664324, w560912.w328518,
    w560912.w927538 (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem w599994 (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (w560912.comp _ (w377625 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w484530 δ θ R (-b) = k := ⟨_, rfl⟩
  have h := w629905 (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end w904492.w455130
end w357961
