import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module
open scoped NNReal Classical

private theorem v767216 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (cl : w325526)
    (P : w877358 k F) : P.val 0 = 0 := (P.v089108 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem w481346 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {P : w877358 k F} {a : F} (h : P.v121985 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.v511322

private theorem v302180 {α : Type} (r : α → α → Prop) (Z : Finset α) (a₀ : α) (h₀ : a₀ ∈ Z) (refl : ∀ a ∈ Z, r a a)
    (symm : ∀ a a', r a a' → r a' a) :
    ∃ R ⊆ Z, a₀ ∈ R ∧ (∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a') ∧ ∀ a' ∈ Z, ∃ a ∈ R, r a a' := by
  obtain ⟨R, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image
    {R : Finset α | R ⊆ Z ∧ a₀ ∈ R ∧ ∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a'} Finset.card
    (Z.powerset.finite_toSet.subset fun R hR => by simpa using hR.1) ⟨{a₀}, by simp [h₀]⟩
  refine ⟨R, h1, h2, h3, fun a' ha' => ?_⟩
  by_contra h
  have hn : a' ∉ R := fun hh => h ⟨a', hh, refl _ ha'⟩
  have := hmax (insert a' R) ⟨Finset.insert_subset ha' h1, Finset.mem_insert_of_mem h2, fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', symm _ _ hxy⟩ h
    · exact absurd ⟨x, hx', hxy⟩ h
    · exact h3 x hx' y hy' hxy⟩
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem w378450 : w788832 := by
  intro cl hC hCe hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β₀ hT hβ₀
  have w151962 := hC L Ω F b S V hb hV f hT.full
  have w481399 : ∀ y : w877358 Ω F, ∃ β, V.w799124 f β ∧ (X.K y ≠ 0 → V.w056596 b f β y) := fun y => by
    by_cases h : X.K y = 0
    · exact ⟨β₀, hβ₀, fun h' => absurd h h'⟩
    · obtain ⟨h1, h2⟩ := hT.w305471 y fun hy => hT.w444202 y hy h
      obtain ⟨β, hβ⟩ := (hCe L Ω F b S V hb hV f hT.full).1 y h1 h2
      exact ⟨β, hβ.1, fun _ => hβ⟩
  choose c hc hc' using w481399
  let W : Finset S.w931005 := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.w091031 γ ≠ 0 := fun γ => by simp [W, w753444.w091031]
  have w512847 : ∀ γ ∈ insert β₀ (X.K.support.image c ∪ W.filter (V.w799124 f)), V.w799124 f γ := fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact hβ₀
    rcases Finset.mem_union.1 hγ with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
      exact hc y
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨R, hR, h₀, hap, w264725⟩ := v302180 (V.w993481 Ω f) _ β₀ (Finset.mem_insert_self _ _)
    (fun γ hγ => w890668 V (w512847 γ hγ)) fun _ _ => w399714
  refine ⟨R, h₀, ⟨fun γ hγ => w512847 γ (hR hγ), hap⟩, ?_, ?_⟩
  · unfold w815563.up
    rw [← cl.w350606 Ω F X, Finset.sum_congr rfl fun β _ => (w171112 (V.w056596 b f β) X.K X.K.support
      fun y _ h => Finsupp.mem_support_iff.2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨β, hβ, hg⟩ := w264725 (c y) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem c hy)))
    have h1 : V.w056596 b f β y := (w151962.w844588 _ _ _ (hc' y (Finsupp.mem_support_iff.1 hy))).2 (w399714 hg)
    rw [Finset.sum_eq_single_of_mem β hβ fun γ hγ w713276 => if_neg fun h =>
      w713276 (hap _ hγ _ hβ ((w151962.w844588 _ _ _ h).1 h1)), if_pos h1]
  · have e : ∑ i, (2 * (w236986 L (S.K i) : ℤ) - 2) = ∑ γ ∈ W, S.w091031 γ := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (cl.w350606 L _ (S.X i)).symm
    unfold w815563.v105279
    rw [e, Finset.sum_congr rfl fun β _ => (w171112 (V.w993481 Ω f β) S.w091031 W
      fun γ _ h => (hW γ).2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_le_sum fun γ hγ => ?_
    by_cases h : V.w799124 f γ
    · obtain ⟨β, hβ, hg⟩ := w264725 γ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h⟩)))
      rw [Finset.sum_eq_single_of_mem β hβ fun δ hδ w713276 => if_neg fun h =>
        w713276 (hap _ hδ _ hβ (w230638 h (w399714 hg))), if_pos hg]
    · rw [Finset.sum_eq_zero fun β _ => if_neg fun hg => h hg.2.1]
      exact (hD L _ (S.X γ.1) γ.2).2.1 (by_contra fun h' => h (hT.inf γ h'))

end w439130.w902588.w984841
