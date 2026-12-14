import P.M08185
import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w468053 : w398987 := by
  intro w222759 w590779 w072722 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have w693447 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have w168633 : ∀ j i, M.w393737 X n i (q j) ≤ 1 := fun j =>
    (w522136 hM w590779 ht hg (by omega) (w693447 j) 1).1 ((w927731 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, w623087 b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    w452376 hM (n := n) (i := i) Finset.univ fun j _ => w755185 hM (h j) (w168633 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (w812382 (b := b) (l j)).v633342 ?_
    rw [w623087, map_zero, sub_zero]
    refine ((w927731 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(w590779 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (w693447 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => w812382 _) i
    exact (hM.w156057 i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [w234658] using ((w590779 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (w693447 j) (w168633 j)
  · obtain ⟨s, hs, h1, rfl⟩ := w222759.w069986 L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((w072722 L Ω F t ht hg X b S M hM).1 _).1 (((w927731 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end w439130.w902588.v581810
