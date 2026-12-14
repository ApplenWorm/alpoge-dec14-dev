import P.M09808
import P.M74644

noncomputable section

namespace w439130.w902588.Pair.w827012

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def w476729 (j : V ≃+ V') (e : Fin r → V) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun i => (0, (j ∘ e) i))

theorem w889747 (j : V ≃+ V') (e : Fin r → V) (a : Fin (r + r) → Ω) :
    ∑ i, a i • w476729 j e i =
      (∑ i, a (Fin.castAdd r i) • e i, ∑ i, a (Fin.natAdd r i) • (j ∘ e) i) := by
  rw [Fin.sum_univ_add]
  ext <;> simp only [w476729, Fin.append_left, Fin.append_right, Prod.fst_sum, Prod.snd_sum, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem w512321 (j : V ≃+ V') (e : Fin r → V) (x y : Fin r → Ω) :
    ∑ i, Fin.append x y i • w476729 j e i = (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) := by
  rw [w889747]
  simp only [Fin.append_left, Fin.append_right]

theorem w107157 {j : V ≃+ V'} {e : Fin r → V} (he : LinearIndependent Ω e)
    (w862095 : LinearIndependent Ω (j ∘ e)) : LinearIndependent Ω (w476729 j e) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [w889747] at ha
  have h1 := Fintype.linearIndependent_iff.mp he _ (congrArg Prod.fst ha)
  have h2 := Fintype.linearIndependent_iff.mp w862095 _ (congrArg Prod.snd ha)
  intro i
  induction i using Fin.addCases with
  | left i => exact h1 i
  | right i => exact h2 i

theorem w565082 (j : V ≃+ V') (e : Fin r → V) :
    Submodule.span Ω (Set.range (w476729 j e)) = both Ω j e := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [w476729, Fin.append_left]
      exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
    | right i =>
      simp only [w476729, Fin.append_right]
      exact Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, Submodule.subset_span ⟨i, rfl⟩⟩
  · rintro ⟨v, w⟩ hvw
    obtain ⟨w573381, hw⟩ := Submodule.mem_prod.mp hvw
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp w573381
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    rw [← w512321]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w980874 {j : V ≃+ V'} {e : Fin r → V} (he : LinearIndependent Ω e)
    (w862095 : LinearIndependent Ω (j ∘ e)) : finrank Ω (both Ω j e) = r + r := by
  rw [← w565082, finrank_span_eq_card (w107157 he w862095), Fintype.card_fin]

theorem w352680 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {j : V ≃+ V'}
    {e : Fin r → V} (h : w430315 b ν e) (h' : w430315 b ν' (j ∘ e)) :
    w430315 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (w476729 j e) := by
  intro a
  rw [w889747]
  simp only
  rw [h, h']
  apply le_antisymm
  · apply sup_le <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (Fin.castAdd r i))
    · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ (Fin.natAdd r i))
  · apply Finset.sup_le
    intro i _
    induction i using Fin.addCases with
    | left i =>
      exact le_sup_of_le_left (Finset.le_sup (f := fun i => b (a (Fin.castAdd r i))) (Finset.mem_univ i))
    | right i =>
      exact le_sup_of_le_right (Finset.le_sup (f := fun i => b (a (Fin.natAdd r i))) (Finset.mem_univ i))

end w439130.w902588.Pair.w827012
