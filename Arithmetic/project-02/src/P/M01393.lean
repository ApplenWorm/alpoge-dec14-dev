import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w279053 : w623912 := by
  intro L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch w144644 ρ o e M w472461 hch
  have := hx.closed
  let S : ℕ → Submodule K W := fun k => Submodule.span K (e '' {j : Fin ρ | (j : ℕ) < k})
  have key : ∀ k, k ≤ ρ → w900565 L Ω (c (S k)) (∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), (M i - D)) ∧
      ch (S k) = ∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), B (M i - D) (M i - D) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : S 0 = ⊥ := by simp [S]
      have w029106 : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < 0) = ∅ := by simp
      rw [h0, w029106, w144644.bot.1, w144644.bot.2, Finset.sum_empty, Finset.sum_empty]
      exact ⟨w900565.rfl, rfl⟩
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      let i : Fin ρ := ⟨k, by omega⟩
      have hS : S (k + 1) = S k ⊔ K ∙ e i := by
        have : {j : Fin ρ | (j : ℕ) < k + 1} = {j : Fin ρ | (j : ℕ) < k} ∪ {i} := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff, i]
          omega
        simp only [S]
        rw [this, Set.image_union, Set.image_singleton, Submodule.span_union]
      have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
        omega
      have hi : i ∉ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k) := by simp [i]
      have w181343 : {j | w790937 o j i} = {j : Fin ρ | (j : ℕ) < k} := by
        ext j
        simp only [Set.mem_setOf_eq, w472461, Fin.lt_def, i]
      have hst : v155653 L Ω G (S k) (e i) (M i) := by
        have := hch i
        rwa [w181343] at this
      have st := w144644.step _ _ _ hst
      rw [hS, hf, Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨?_, by linarith [st.2, ih.2]⟩
      have := st.1.add ih.1
      rwa [sub_add_cancel] at this
  obtain ⟨w456038, w475049⟩ := key ρ le_rfl
  have hS : S ρ = ⊤ := by
    have : {j : Fin ρ | (j : ℕ) < ρ} = Set.univ := Set.eq_univ_of_forall fun j => j.isLt
    simp only [S]
    rw [this, Set.image_univ, Basis.span_eq]
  have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < ρ) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hS, hf] at w456038 w475049
  exact ⟨w456038, w475049⟩

end w439130.w893729.w657597
