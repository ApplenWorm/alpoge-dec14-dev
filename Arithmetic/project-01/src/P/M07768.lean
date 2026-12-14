import P.M44927

noncomputable section

open MvPolynomial w341306 w675311.w124916 w740347.w196953.J

namespace w675311.G

theorem w740591.v704198 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R}
    (h : IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  h ▸ IntermediateField.fg_adjoin_of_finite ((Set.finite_range fun q : Fin N × Fin N => x q.1 / x q.2).subset
    fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)

open w844658 w108747 in
theorem w322837 : w369354 → w454377 → w549447 → w194591 → w655487 := by
  intro _ w446746 w032096 cr N n r r' K R _ _ _ _ x x' ψ ψ' v v' g ⟨z, D, m, tb, du, m0, w510753, ge⟩ w942729 O w628036
  have f := w357546 (w740591.v704198 v.choose_spec.choose_spec.2.2.2) tb du
  obtain ⟨⟨u, c, h⟩, -⟩ := w032096 N n K R x z D O v f w628036
  obtain ⟨⟨u', c', -⟩, -⟩ := w032096 N n K R x' z D O v' f w628036
  obtain ⟨i, hi⟩ := ge O w628036
  have w271445 := pow_ne_zero m c.2.1
  have k : O.valuation (w707046 D u ^ m) ≤ O.valuation (ψ' i) := ((map_pow _ _ _).trans_le
    (pow_le_pow_left' (cr N n K R x' z D O v' f w628036 N r x ψ u' u g c' c.1) m)).trans (hi u' c'.1)
  have i0 : ψ' i ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 w271445).trans_le k)
  obtain ⟨B, e, d, -⟩ := w446746 N K R x O (v164908 (h m _ (w510753 i))) w628036
  obtain ⟨B', e', -, -, le⟩ := w446746 r' K R ψ' O (Function.ne_iff.2 ⟨i, i0⟩) w628036
  have a : ∀ j, ψ' j / w707046 D u ^ m ∈ B := fun j => by
    have := h m _ (w510753 j)
    rwa [← e] at this
  rw [w942729 O w628036, ← e, ← e']
  refine (le i i0).2 B d fun j => ?_
  rw [← div_div_div_cancel_right₀ w271445, div_eq_mul_inv]
  exact B.mul_mem (a j) ((d _ (a i)).2 ((w824676 w271445).2 (((w269440 w271445).1 (d _ (a i)).1).antisymm k)))

end w675311.G
