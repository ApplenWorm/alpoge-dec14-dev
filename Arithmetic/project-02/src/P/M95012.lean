import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w176544 : w254611 := by
  intro Ω V _ _ _ b A r e li hA h a
  refine IsLeast.csInf_eq ⟨⟨r, a, e, hA, fun i => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i), rfl⟩, ?_⟩
  rintro s ⟨m, c, q, hq, hc, he⟩
  choose x h1 h2 using fun i => h _ (hq i)
  refine Finset.sup_le fun j _ => ?_
  rw [Fintype.linearIndependent_iffₛ.1 li a (fun j => ∑ i, c i * x i j) (by
    simp only [he, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← h2]) j]
  exact b.map_sum_le fun i _ => by rw [map_mul]; exact (mul_le_of_le_one_right' (h1 i j)).trans (hc i)

end w439130.w902588.w880667
