module
public import P.M68287

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w789477 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Z₁ : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w890806 : w369767 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : w129042 L B) (s : v617641) :
    ∃ u : ℕ → v617641,
      dist (w474316 S L r N ℓ (fun _ => 0) Z s)
          (w494603 S L B Z s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ^ 2 ≤ w739605 p r n ∧
      dist (w474316 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (w494603 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ^ 2 ≤ w739605 p r n := by
  obtain ⟨u, hu⟩ := w690941 S hW hn hp hrp L hN ℓ hℓ hB s
  have w512847 : w369767 Z := w369767.v206528 (E := Z) (E' := Z₁) w890806
  have w796781 : w369767 (fun ω => Z ω + Z₁ ω) := w369767.v206528 (w369767.w153800 (E := Z) (E' := Z₁) w890806 id)
  exact ⟨u, hu Z w512847, hu _ w796781⟩

end w920300.w651662
