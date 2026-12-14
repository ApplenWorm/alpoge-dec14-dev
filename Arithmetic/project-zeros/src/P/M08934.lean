module
public import P.M95519
public import P.M50206
public import P.M37551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w832911
open w357961 w903466 v767560
open Set

theorem w163499 {𝔏 : Type} [w694147 𝔏] (u : w560912 𝔏) {lo hi : ℝ} (w475534 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ w530770 (w560912.v777704 B) u - w530770 (w560912.v777704 A) u ∧
      w530770 (w560912.v777704 B) u - w530770 (w560912.v777704 A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.v933416 (-lo)).step 0 = ⊤ := by rw [w560912.w328518]; simpa using hlo
  have w800729 : ∀ a, hi - lo < a → (u.v933416 (-lo)).step a = ⊥ := fun a ha => by
    rw [w560912.w328518]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := w883580.Field.w800375 (u.v933416 (-lo)) le_rfl (by linarith) hs0 w800729 hAB
  rw [w560912.w744319, w560912.w744319, w560912.w489059, w560912.w489059] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end w883580.Field.w832911
