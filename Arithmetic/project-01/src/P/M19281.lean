import P.M68290
import P.M89009
set_option autoImplicit false

namespace w675311.G
open w360610
theorem w261846 : w369354 → w454377 → w549447 → w194591 → w324492 → w464498 → w873875 := by
  intro o w446746 w032096 cr w130284 w590779 N r K R _ _ _ _ x x' ψ v v' G O w628036
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have w357546 : w803620.w387038 z D := ⟨v704198 g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := v164908 g (tb.1.transcendental 0)
  have w336534 := v164908 g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, m768693⟩, h⟩ := w446746 N K R x O x0 w628036
  obtain ⟨B', e', -, ⟨l, w702372, w222759⟩, h'⟩ := w446746 N K R x' O w336534 w628036
  have f := v099498 g i0 ((h i i0).1 m768693)
  have := w348245 f
  have nm := (w032096 N 2 K R x z D O v w357546 w628036).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := w590779 N K R B O (fun j => x' j / x' l) d nm w222759 fun U w116464 m j => by_contra fun n => by
    have w121314 (c : K) : algebraMap K R c ∈ U := (w116464 _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := w446746 N K R x U x0 w121314
    obtain ⟨A', a', dA, -, k'⟩ := w446746 N K R x' U w336534 w121314
    have my := (k' l w702372).1 m
    have nm' := (w032096 N 2 K R x' z D U v' w357546 w121314).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := v537254 o.w102785 w357546.fg tb w116464 dA f (v099498 g' w702372 my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := w032096 N 2 K R x z D U v w357546 w121314
    have le : A ≤ B := (k i i0).2 B w116464 ((h i i0).1 m768693)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have w383109 (j) : w j ∈ w124916.v349236 K x' U := by
      rw [← a']
      exact s j
    exact (w130284 K R U z w u D w357546 p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v w357546 w121314 N r x' ψ u w G c w383109)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l w702372).2 B d key)
end w675311.G
