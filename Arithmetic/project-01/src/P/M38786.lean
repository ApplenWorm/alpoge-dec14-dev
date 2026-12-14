import P.M83515
import P.M43759

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.w078010.w973124.w262670
open w351061 (ht)

private theorem w309533 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {w568087 : InfinitePlace F → v088177 ι}
    {κ₁ : FinitePlace F → v088177 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : w620987 K D W x J u w568087 κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (w568087 v).e l → v (x l) ≤ 1) ∧ ((w568087 v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact w613892 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem w255544 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {w568087 : InfinitePlace F → v088177 ι}
    {κ₁ : FinitePlace F → v088177 ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : w620987 K D W x J u w568087 κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact w613892 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact w613892 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem w330358 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem w427829 : w014904 := by
  intro F ι φ _ _ _ _ K D W x J u w568087 κ₁ S sh a b l₁ e t hx hK ha hb
  have key := w542207 (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using w309533 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using w255544 hx hK w l₁)
  rw [key, w330358]
  exact le_of_eq (by ring)

end w439130.w078010
