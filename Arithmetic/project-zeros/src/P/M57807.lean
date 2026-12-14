module

public import P.M64412

@[expose] public section

open Polynomial
noncomputable section
namespace w357961.w080701.w598954

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem w489955 (f g : k[X]) : w555703 (f.map φ) (g.map φ) = w555703 f g := by
  simp [w555703]
theorem w165818 (l : OnePoint k) (f g : k[X]) :
    w465446 (l.map φ) (f.map φ) (g.map φ) = (w465446 l f g).map φ := by
  induction l using OnePoint.rec <;> simp [w465446]
theorem w165177 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    w698702 (b.map φ) D (q.map φ) = w698702 b D q := by
  induction b using OnePoint.rec <;> simp [w698702, ← eq_rootMultiplicity_map φ.injective]
theorem w275140 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    w161648 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = w161648 a b l f g := by
  unfold w161648
  rw [w165818, w489955, w165177]
  split_ifs <;> simp_all
theorem w850233 (x y : k) : v455516 (φ x) (φ y) = (v455516 x y).map φ := by
  by_cases x = 0 <;> simp_all [v455516]
theorem w564068 (f g : k[X]) (s : OnePoint k) :
    w689577 (f.map φ) (g.map φ) (s.map φ) = (w689577 f g s).map φ := by
  induction s using OnePoint.rec <;> simp [w689577, w489955, ← w850233]
end w357961.w080701.w598954
