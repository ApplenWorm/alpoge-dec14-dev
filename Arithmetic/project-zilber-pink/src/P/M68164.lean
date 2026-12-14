module

public import P.M53389
public import P.M10057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466

def w005858 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem w162206 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → w131897 → ZMod m} {V V' : σ → w131897 → ℤ} (hE : w098394 τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (w739054 : v780494 (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (w551961 : 0 ≤ τ) : w098394 τ' (w026286 E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have w242663 : 0 ≤ τ₀ := le_trans (w063112.w814336 _) w739054
  refine ⟨?_, fun α => ?_⟩
  · have h := w063112.w523873 hU (w005858 i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [w026286, w005858]
    · simp [w026286, w005858, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | w026286 E α j (u : ZMod m) α ω ≠ w398963 m (V' α) ω} ⊆
          ({ω | E α ω ≠ w398963 m (V α) ω} ∪ {ω | E j ω ≠ w398963 m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [w026286, Function.update_self, w398963] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc v780494 (fun ω => w026286 E α j (u : ZMod m) α ω ≠ w398963 m (V' α) ω)
          ≤ w682678.real (({ω | E α ω ≠ w398963 m (V α) ω} ∪ {ω | E j ω ≠ w398963 m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ w682678.real ({ω | E α ω ≠ w398963 m (V α) ω} ∪ {ω | E j ω ≠ w398963 m (V j) ω}) +
              w682678.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (w682678.real {ω | E α ω ≠ w398963 m (V α) ω} + w682678.real {ω | E j ω ≠ w398963 m (V j) ω}) +
              w682678.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact w739054
        _ ≤ τ' := by linarith
    · have h1 : w026286 E i j (u : ZMod m) α = E α := by
        simp [w026286, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem w178017.w190463 (w : w178017) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n a E = (w.core P).v133105 (Cone.v896483 (w.sys P h) n a fun ω α => E α ω) := by
  simp only [w178017.v896483, w178017.v439092, dite_eq_left, h, Cone.v896483]
  rw [w544622]

end w883580
