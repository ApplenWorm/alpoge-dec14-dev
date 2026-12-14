module
public import P.M67883
public import P.M89979

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328.w225903
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w234746 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w977476 (g : w566519) (n iA w563421 j i : ℕ) : (w201748 g n iA w563421 j).f i ≤ 1 := by
  unfold w201748
  split_ifs
  · simp only [w566519.w368565]
    split_ifs <;> omega
  · simp [w218061]

theorem w727273 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : w439960 n iL f j i ≤ f i := by
  unfold w439960
  split_ifs <;> omega

theorem w468358 {g : w566519} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (v921748 L)} (iA w563421 : κ → ℕ)
    (S : κ → v088177 g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : w849085 n (w652656 (Ps := Ps) g σ n iA w563421 S (Sum.inr x, τ')) := by
  simp only [w652656]
  split_ifs with hσ
  · exact w234746 n
  · refine v088177.w984150 _ fun i => ?_
    have h1 := w977476 g n (iA x.2.1) (w563421 x.2.1) (x.2.2.1 + 1) i
    have h2 := (w727273 n (w740515 g (iA x.2.1) (w147085 x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [w078492, w148808, w218061]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem w100775 {g : w566519} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (v921748 L)} (iA w563421 : κ → ℕ)
    (S : κ → v088177 g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (w477810 g T).w616240 (w652656 (Ps := Ps) g σ n iA w563421 S (Sum.inr x, τ')) := by
  simp only [w652656]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact w855933 (v088177.w744601 _)

theorem w991911 {g : w566519} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (v921748 L)} (iA w563421 : κ → ℕ)
    (S : κ → v088177 g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    w652656 (Ps := Ps) g σ n iA w563421 S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [w652656]
  split_ifs with hσ
  · simp
  · exact v088177.w269961 _ m μ

theorem w512259 {g : w566519} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (v921748 L)} (iA w563421 : κ → ℕ)
    (S : κ → v088177 g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    w652656 (Ps := Ps) g σ n iA w563421 S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [w652656, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := w637195 g σ n (iA α) (w563421 α) (w740515 g (iA α) (w147085 (p : v921748 L))) (S α) (hS α) τ'
    funext m μ
    simp only [v088177.w321324, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end w883580.Field.v690086.w993584.w057328.w225903
