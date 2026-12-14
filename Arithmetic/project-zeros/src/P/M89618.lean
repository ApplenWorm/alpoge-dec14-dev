module
public import P.M24607

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366

open w883580 w357961 w357961.w080701 w903466

theorem v973109 {A : v746865} {k : ℕ} (D : w904492.v999155 A.M k) (g' : Matrix (Fin 2) (Fin 2) ℚ) (hg' : g'.det ≠ 0)
    (hap : ∀ u, D.g u 0 0 * g' 0 1 ≠ D.g u 0 1 * g' 0 0) (y : A.M.F) (R : ℕ) (hy : w904492.w327685 y R) :
    ∃ D' : w904492.v999155 A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧ (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧
      (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧ D'.g (Fin.last k) = g' ∧ D'.z (Fin.last k) = y ∧
      D'.R (Fin.last k) = R := by
  have w557112 : ∀ v : Fin (k + 1), (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v).det ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simpa using hg'
    | cast u => simpa using D.det u
  have w106440 : Pairwise fun v w : Fin (k + 1) =>
      Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 0 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 1 ≠
        Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 1 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 0 := by
    intro v w hvw
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact absurd rfl hvw
      | cast u =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h
        exact hap u (by linear_combination -h)
    | cast u =>
      induction w using Fin.lastCases with
      | last => simpa using hap u
      | cast u' =>
        simp only [Fin.snoc_castSucc]
        exact D.w560302 fun h => hvw (by rw [h])
  refine ⟨⟨Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g', w557112, w106440, Fin.snoc (α := fun _ => A.M.F) D.z y,
    Fin.snoc (α := fun _ => ℕ) D.R R, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simpa using hy
    | cast u => simpa using D.int u
  all_goals first | (intro u; simp) | simp

theorem w176923 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (w512847 : w369767 Z) : ∃ B : w036615, B.Is Z := by
  have hloc : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep Z (fun _ : w131897 => ()) := by
    refine ⟨w512847.1, hloc, fun c z => ?_⟩
    simp [v780494]
  obtain ⟨B, hB, -⟩ := w512847.w503276 hind
  exact ⟨B, hB⟩

end w920300.v307400.w407366
