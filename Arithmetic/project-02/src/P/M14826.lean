import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w148179 : w295992 := by
  intro c k F _ _ _ hc X
  have : CharZero k := hc.w734117
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨G, _, _, _, _, _, _, hG, hE⟩ := c.w521761 k F (AlgebraicClosure F)
  obtain ⟨hD, hA⟩ := c.w344384 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨hP, hU⟩ := c.w318391 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨D', hD'⟩ := hD X.D
  have key : ∀ (P : w877358 k F) (P' : w877358 (AlgebraicClosure F) G),
      (∀ f, P'.v121985 (algebraMap F G f) = P.v121985 f) ↔ P'.R.comap (algebraMap F G) = P.R := by
    intro P P'
    constructor
    · intro h
      ext f
      rw [ValuationSubring.mem_comap, c.w130204 _ _ P', c.w130204 _ _ P]
      unfold w877358.v494659
      rw [h f, map_eq_zero]
    · intro h
      rcases hP P' with ⟨P₀, h₀, h₁⟩ | h₀
      · obtain rfl : P₀ = P := w086525 (h₀.symm.trans h)
        exact h₁
      · refine absurd ?_ P.ne_top
        rw [← h, eq_top_iff]
        intro f _
        rw [ValuationSubring.mem_comap, c.w130204 _ _ P']
        exact h₀ f
  refine ⟨{ Φ := AlgebraicClosure F, G := G, i := IsScalarTower.toAlgHom k F _, j := IsScalarTower.toAlgHom k F G
            Y := ⟨algebraMap F G X.x, D', by rw [hD', X.hD, map_one]⟩
            w363672 := fun e => ?_
            w858492 := c.w680357 k F (AlgebraicClosure F) G hc hG hE
            inj := hE.2
            frame := ⟨rfl, hD'⟩
            w683356 := fun P' => (hP P').imp (fun ⟨P, _, h⟩ => ⟨P, h⟩) id
            above := fun P => ?_
            w107538 := fun d a h => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) e
    exact ⟨p, hp, he⟩
  · obtain ⟨P', h, hu⟩ := hU P
    exact ⟨P', (key P P').2 h, fun P'' h'' => hu P'' ((key P P'').1 h'')⟩
  · obtain ⟨a', ha', -⟩ := c.w890302 F (AlgebraicClosure F) a
    obtain ⟨A, h₁, h₂⟩ := hA a a' d h fun e => by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F), ha', h e, ← IsScalarTower.algebraMap_apply]
    exact ⟨a', A, h₂, ha', h₁⟩

end w439130.w902588.v878938
