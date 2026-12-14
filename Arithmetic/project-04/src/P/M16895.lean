import P.M37953

noncomputable section

open Matrix

namespace w439130.w772194.v795747.w763078

open w439130.w772194 w439130.w772194.w365574

theorem w440728 {c P : ℕ} (G : Fin (c + 1) → v506607 P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : v506607 P) :
    (w060801 G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (w060801 (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (w060801 G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [w060801, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (w060801 G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      w060801 (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [w060801]
    · simp [w060801, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [w060801, Fin.val_succ]

theorem w666782 {c P : ℕ} (G : Fin (c + 1) → v506607 P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → v506607 P) (w : v506607 P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (w060801 (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (w060801 G (Fin.cons l β) w).det = 0 := by
    have hB : w060801 G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [w060801]
    rw [hB]
    refine w217116 _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [w440728] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (w060801 (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (w060801 (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end w439130.w772194.v795747.w763078
