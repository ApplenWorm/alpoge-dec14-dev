import Mathlib
import P.M17078
set_option autoImplicit false

namespace w230523
open Matrix

private lemma w461804 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    v407895 E (w011396 a) (w011396 b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [v407895, w011396, dotProduct, mulVec, Matrix.map_apply]

private lemma w431123 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (v099498 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← w461804]
  have h1 : v099498 2 a = (1 / 2 : ℝ) • w011396 a := by
    ext i; simp [v099498, w011396]; ring
  have h2 : w011396 (2 • b') = (2 : ℝ) • w011396 b' := by
    ext i; simp [w011396]
  rw [h1, h2]
  simp only [v407895, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem w448363 : v191352 → w171972 → w790561 → w998768 → w938617 := by
  intro hA1 w221389 w726338 w522864 ι _ _ R₀ hR hκ
  obtain ⟨c, w747348, hc⟩ := w644890 (Fintype.card ι) R₀ hR hκ
  refine ⟨c, w299695.up w747348, ?_⟩
  clear w747348 hκ hR
  intro E J θ k _ η L N' ω W hθ hdom hN' w188591 w640264 hω w038838 w779677 hW
  have w525928 : w011396 ω ≠ 0 := by
    intro h
    apply w038838
    funext i
    simpa [w011396] using congrFun h i
  have hs : 0 < w142498 E J (w011396 ω) := hθ.w455305.pos _ w525928
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (w142498 E J (w011396 ω)) hdom.nonneg hs
  have w578199 : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * w062698 E (y i) θ x = 0 := by
    intro y hy
    exact w726338 ι E J _ (fun i => w062698 E (y i) θ) L N' ω W hN' w188591
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.w499379) hW
      (w221389 ι E J θ k η L N' M ω y hθ hdom hN' w188591 hω w038838 w779677 hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, w522544, hδr, hδ⟩ :=
    w522864 ι E θ L W _ hθ.w455305.w313531 ⟨v099498 2 a, w431123 E L w640264 a, ha⟩ w578199
  refine ⟨δ, w522544, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end w230523

