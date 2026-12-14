module

public import P.M30018

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w989773

open w883580 w357961 w357961.w080701 w903466 w904492 w920300.v307400

theorem w461512 (w : w883580.w178017) {m : ℕ} (D : w904492.v999155 w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.v090508 (X u) (ρ u) (B u) (o u)) (w080981 : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = w904492.w381057 R (t u • X u)) :
    ∃ D' : w904492.v999155 w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.w152852 (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.v565840.v892529 p) (D'.v565840.v892529 p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => w947691.w735753 (hX u) (ht u) (w080981 u)
  choose z hzI w191572 w201816 w775185 hzi using hs
  have hint : ∀ u, w904492.w327685 (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : w904492.v999155 w.A.M m := ⟨D.g, D.det, D.w560302, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, w191572, w201816, w775185, ?_⟩
  intro p hp
  refine (w904492.w477901 D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end w920300.v307400.w989773
