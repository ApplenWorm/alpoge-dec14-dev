import P.M72197

namespace w439130.w705092.v256363
open _root_.w439130.w705092.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma w329575 (hW : w014962) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.v895175 (d + 2)))
    (h : ∀ v i, v380217 ε v (φ (gen i)) = v380217 ε' v (φ (gen i))) (v : V) (g : Order.v895175 (d + 2)) :
    v380217 ε v g = v380217 ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.v895175 (d + 2)),
      v380217 η w (x * y) = v380217 η (v380217 η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have w313712 : ∀ (η : Fin (d + 2) → Sym2 V) w, v380217 η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, w313712, w313712]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc v380217 ε v (φ x)⁻¹ = v380217 ε' (v380217 ε' (v380217 ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, w313712]
      _ = v380217 ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, w313712]

theorem w407335 : w972133 := by
  intro w664639 w418712 hW hC hSC d V _ _ ε π φ ε' hφ hε w519863
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', w076961 π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      w891620 ψ ε ε'' := by
    refine w418712 (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [v394181, v333374]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, w120650⟩
      obtain ⟨σ, hσ⟩ := (w664639 (d + 2) a b).1 hab
      have w713276 : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (v388146 (ε'' a))),
        ((w664639 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (v388146 (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' w120650).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne w713276.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, w120650⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have w234761 : ∀ v g, v380217 ε' v g = v380217 ε'' v g := by
    refine w329575 hW φ fun v i => ?_
    rw [w519863 v i, (w120650.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have w702202 : ∀ i, v388146 (ε' i) = v388146 (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, w234761]
  rw [(hC d V ε'').2.2 ε' hnd w702202]
  exact w120650

end w439130.w705092.v256363
