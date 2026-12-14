module

public import P.M64412
import P.M54101
import P.M57807

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def w458668 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1),
    C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem w920505 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) :
    w458668 γ D q = w598954.v121055 γ D q := by
  simp only [w458668, w598954.v121055, w598954.w322277, algebraMap_eq]
theorem w106976 (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (w458668 γ (w555703 f g) f) (w458668 γ (w555703 f g) g) ∧
      w057002 a N b l (w458668 γ (w555703 f g) f) (w458668 γ (w555703 f g) g) =
        w057002 a N (fun v => γ • b v) l f g ∧
      ∀ s, w689577 (w458668 γ (w555703 f g) f) (w458668 γ (w555703 f g) g) s =
        w689577 f g (γ • s) := by
  simp only [w920505]
  exact ⟨w598954.w441884 γ h,
    by simp only [w057002, w598954.w662080 γ h, w598954.w374275 γ _ _ _ h],
    w598954.w535760 γ h⟩
theorem w429592 (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      w057002 a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        w057002 a N b l f g ∧
      ∀ s, w689577 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • w689577 f g s := by
  exact ⟨w598954.w188689 γ h,
    by simp only [w057002, w598954.w635759 γ h, w598954.w094110 γ _ _ _ h],
    w598954.w057207 γ h⟩
omit [DecidableEq k] in
theorem w432981 {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : w057002 a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      w057002 a N b l f g ∧
      ∀ s, w689577 (f.map φ) (g.map φ) (s.map φ) = (w689577 f g s).map φ := by
  exact ⟨by simp only [w057002, w598954.w489955, w598954.w275140],
    w598954.w564068 φ f g⟩
end w357961.w080701
