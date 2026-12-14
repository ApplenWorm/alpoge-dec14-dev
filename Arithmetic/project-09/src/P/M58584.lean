module

public import P.M84136
public import P.M60539

@[expose] public section

open Matrix Finset
noncomputable section
namespace w357961.v174784.w303464
open v747052 v747052.Sub

variable {M N : v747052.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem w120499 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (w270753 q U).map p = w270753 (p * q) U := by
  unfold w270753
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.v732127 p) (Sub.v985778 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.v708928 p _ (U i)

theorem w745588 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    w270753 (fromCols q q') (Sum.elim U U') = w270753 q U ⊔ w270753 q' U' := by
  unfold w270753
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem w889764 [DecidableEq κ] (K : κ → M.Sub Unit) :
    w270753 (1 : Matrix κ κ ℚ) K = w581994 (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine w730841 (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.v345744 (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem w612125 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (w581994 p K).v663963 q = w581994 (p * q) K := by
  unfold w581994
  rw [Finset.apply_inf_eq_inf_comp (Sub.v663963 q) (Sub.v584414 q) (Sub.v726718 q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.v915491 _ q (K i)

theorem w517547 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (w270753 q U) = w270753 q (φ.app Unit ∘ U) := by
  unfold w270753
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.w169061 _ _

theorem w843690 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (w581994 p K) = w581994 p (φ.app Unit ∘ K) := by
  unfold w581994
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.w884161 _ _

end w357961.v174784.w303464
