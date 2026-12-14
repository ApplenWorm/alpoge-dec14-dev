import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w361119 : w234341 := by
  intro w265480 K L Ω F _ _ _ _ _ _ t ht X b S M hP s W U hs hW hU h
  have hM := K.fill L Ω F t ht X b S M hP
  obtain ⟨r, e, he, hon⟩ := hM.dim s W hs hW
  have em : ∀ j, e j ∈ W := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have w070244 : ∀ j i, M.v i (e j * s i) ≤ 1 := fun j i =>
    (Finset.le_sup (f := fun i => M.v i (e j * s i)) (Finset.mem_univ i)).trans ((w927731 hon).1 j).le
  have comb : ∀ (l : Fin r → L) i, M.v i ((∑ j, algebraMap L Ω (l j) • e j) * s i) ≤ 1 ∧
      M.red i ((∑ j, algebraMap L Ω (l j) • e j) * s i) = (∑ j, l j • fun i => M.red i (e j * s i)) i := fun l i => by
    have a := fun j => w048352 hM (w812382 (l j)) (w070244 j i)
    simpa only [Finset.sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply, fun j => (a j).2] using
      (hM.tow398337.w503447 Finset.univ _ fun j _ => (a j).1).symm
  have li : LinearIndependent L fun j i => M.red i (e j * s i) := Fintype.linearIndependent_iff.2 fun l hl j => by
    refine (w812382 (b := b) (l j)).v633342 ?_
    rw [w623087, map_zero, sub_zero]
    refine ((w927731 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i _ => ?_)
    exact (hM.w156057 i _ (comb l i).1).1 ((comb l i).2.trans (congrFun hl i))
  have le : Submodule.span L (Set.range fun j i => M.red i (e j * s i)) ≤ U :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h _ (em j) (w070244 j))
  have e1 : finrank Ω (Submodule.span Ω (Set.range e)) ≤ _ :=
    (finrank_range_le_card e).trans (finrank_span_eq_card li).ge
  rw [he] at e1
  refine ⟨e1.trans (Submodule.finrank_mono le), fun h' y hy => ?_⟩
  obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1
    ((Submodule.eq_of_le_of_finrank_le le (h'.trans e1)).ge hy)
  exact ⟨_, W.sum_mem fun j _ => W.smul_mem _ (em j), comb l⟩

end w439130.w902588.w880667
