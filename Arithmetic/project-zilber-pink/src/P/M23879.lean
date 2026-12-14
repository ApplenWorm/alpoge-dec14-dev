module
public import P.M23836
public import P.M72875
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w467527 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) {Δ : Type} {Z : w131897 → Δ}
    (hXZ : Indep X Z) (w568087 : Δ → ℤ) {b : ℝ} (hκ : ∀ c, |(w568087 c : ℝ)| ≤ b) (m : ℕ) [NeZero m] :
    ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E Z ∧ v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) ≤ (m : ℝ) / q ∧
      v780494 (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod m) ≠ w398963 m (w136914 (v156606 X (w568087 ∘ Z))) ω) ≤ (m : ℝ) / q + b / q := by
  obtain ⟨E₀, w636585⟩ := w104564 (m := m) hX
  obtain ⟨E, w904687, w952469, w455779⟩ := w181844.w477446 (V := w398963 m (w136914 X)) hXZ
    (fun ω ω' h => by simp only [w398963, w136914, h]) w636585.w405995
  have w478534 : Indep E Z := v724198.w838602 (Y := E) w952469 (fun ω ω' h => congrArg Prod.fst h)
  have hE : v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) ≤ (m : ℝ) / q := le_trans w455779 w636585.2
  refine ⟨E, w904687, w478534, hE, ?_⟩
  have hw := w357961.w080701.w401992 hX (v724198.w667195 (Y := w568087 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h]))
    (fun ω => hκ (Z ω))
  refine le_trans (v724198.w268309 (B := fun ω => E ω ≠ w398963 m (w136914 X) ω)
    (C := fun ω => w136914 (v156606 X (w568087 ∘ Z)) ω ≠ w136914 X ω + (w568087 ∘ Z) ω) ?_) (add_le_add hE hw)
  intro ω hB hC hA
  apply hA
  push_neg at hB hC
  simp only [w398963] at hB ⊢
  rw [hB, hC, Int.cast_add, Function.comp_apply]

theorem w256455 {q q' : ℕ} [NeZero q] [NeZero q'] {X : w131897 → ZMod q} {Y' : w131897 → ZMod q'}
    (hXY : w369767 (v908891 X Y')) (m : ℕ) [NeZero m] :
    ∃ E w614549 : w131897 → ZMod m, w369767 (v908891 E w614549) ∧ v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) ≤ (m : ℝ) / q ∧
      v780494 (fun ω => w614549 ω ≠ w398963 m (w136914 Y') ω) ≤ (m : ℝ) / q' ∧
      v780494 (fun ω => E ω + w614549 ω ≠ w398963 m (w136914 (v156606 X (w136914 Y'))) ω) ≤ (m : ℝ) / q + (m : ℝ) / q' + (q' : ℝ) / q := by
  obtain ⟨hX, hY, w001648⟩ := w250976.1 hXY
  obtain ⟨F₀, hF₀⟩ := w104564 (m := m) hY
  obtain ⟨w614549, w532379, w290780, w367906⟩ := w181844.w477446 (V := w398963 m (w136914 Y')) w001648.symm
    (fun ω ω' h => by simp only [w398963, w136914, h]) hF₀.w405995
  obtain ⟨E₀, w636585⟩ := w104564 (m := m) hX
  obtain ⟨E, w904687, w952469, w455779⟩ := w181844.w477446 (V := w398963 m (w136914 X)) w290780.symm
    (fun ω ω' h => by simp only [w398963, w136914, h]) w636585.w405995
  have hind : Indep E w614549 :=
    v724198.w667195 (Y := w614549) (v724198.w838602 (Y := E) w952469 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : v780494 (fun ω => E ω ≠ w398963 m (w136914 X) ω) ≤ (m : ℝ) / q := le_trans w455779 w636585.2
  have w676859 : v780494 (fun ω => w614549 ω ≠ w398963 m (w136914 Y') ω) ≤ (m : ℝ) / q' := le_trans w367906 hF₀.2
  refine ⟨E, w614549, w250976.2 ⟨w904687, w532379, hind⟩, hE, w676859, ?_⟩
  have hw := w357961.w080701.w401992 hX (v724198.w667195 (Y := w136914 Y') w001648 (fun ω ω' h => by simp only [w136914, h]))
    (fun ω => by rw [abs_of_nonneg (w181844.w675263 Y' ω)]; exact w181844.w413338 Y' ω)
  have h2 : v780494 (fun ω => w614549 ω ≠ w398963 m (w136914 Y') ω ∨ w136914 (v156606 X (w136914 Y')) ω ≠ w136914 X ω + w136914 Y' ω) ≤
      (m : ℝ) / q' + (q' : ℝ) / q :=
    le_trans (v724198.w268309 (fun ω h1 h2 h => h.elim h1 h2)) (add_le_add w676859 hw)
  refine le_trans (v724198.w268309 (B := fun ω => E ω ≠ w398963 m (w136914 X) ω)
    (C := fun ω => w614549 ω ≠ w398963 m (w136914 Y') ω ∨ w136914 (v156606 X (w136914 Y')) ω ≠ w136914 X ω + w136914 Y' ω) ?_) ?_
  · intro ω hB hC hA
    apply hA
    push_neg at hB hC
    simp only [w398963] at hB hC ⊢
    rw [hB, hC.1, hC.2, Int.cast_add]
  · linarith

end w883580
