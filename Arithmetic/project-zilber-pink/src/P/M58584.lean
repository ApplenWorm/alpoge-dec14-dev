module

public import P.M84136
public import P.M60539

@[expose] public section

open Matrix Finset
noncomputable section
namespace w357961.v174784.w303464
open v747052 v747052.Sub

variable {M N : v747052.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem w120499 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (w270753 q U).map p = w270753 (p * q) U := by
  rw [w270753, apply_sup_eq_sup_comp _ (v732127 p) (v985778 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.w818639]
  congr 1

theorem w745588 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    w270753 (fromCols q q') (Sum.elim U U') = w270753 q U ⊔ w270753 q' U' := by
  rw [w270753, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem w889764 [DecidableEq κ] (K : κ → M.Sub Unit) :
    w270753 (1 : Matrix κ κ ℚ) K = w581994 (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.v750146.1 ((Sub.w818639 _ _ _).le.trans ?_)
    rw [Sub.v345744.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.v117787 (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert w679744 (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine w730841 (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.v345744.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.v345744 (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem w612125 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (w581994 p K).v663963 q = w581994 (p * q) K := by
  rw [w581994, apply_inf_eq_inf_comp _ (v584414 q) (v726718 q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.v915491 _ q (K k)).trans (by congr 1)

theorem w517547 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (w270753 q U) = w270753 q (φ.app Unit ∘ U) := by
  simp [w270753, map_finset_sup, Hom.w294839, Function.comp_def]

theorem w843690 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (w581994 p K) = w581994 p (φ.app Unit ∘ K) := by
  simp only [w581994, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.w884161 _ _

end w357961.v174784.w303464
