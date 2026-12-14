import P.M74189
noncomputable section
namespace w439130.w618655
open scoped Classical

namespace w160567

theorem v304917 {ι : Type} [Finite ι] (g : ι → ℝ) (i : ι) : g i ≤ ⨆ j, g j :=
  le_ciSup (Set.finite_range g).bddAbove i

theorem w828648 {ι : Type} [Finite ι] (g : ι → ℝ) : (∃ i, g i = ⨆ j, g j) ∨ (⨆ j, g j) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact .inr (Real.iSup_of_isEmpty g)
  · exact .inl exists_eq_ciSup_of_finite

theorem v574921 {ι : Type} [Finite ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {c : ℝ} (h₁ : ∀ i, g i ≤ c)
    (h₂ : (∃ i, g i = c) ∨ c = 0) : ⨆ i, g i = c := by
  rcases h₂ with ⟨i, e⟩ | e
  · exact le_antisymm (Real.iSup_le h₁ (e ▸ hg i)) (e ▸ v304917 g i)
  · exact le_antisymm (Real.iSup_le h₁ e.ge) (e ▸ Real.iSup_nonneg hg)

theorem v044886 {K L : Type} [Finite K] [Finite L] (a : K → ℝ) (b : L → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ l, 0 ≤ b l) : ⨆ q : K × L, a q.1 * b q.2 = (⨆ k, a k) * ⨆ l, b l := by
  refine v574921 _ (fun q => mul_nonneg (ha _) (hb _))
    (fun q => mul_le_mul (v304917 a _) (v304917 b _) (hb _) (Real.iSup_nonneg ha)) ?_
  rcases w828648 a with ⟨k, w568829⟩ | w568829
  · rcases w828648 b with ⟨l, el⟩ | el
    · exact .inl ⟨(k, l), by rw [w568829, el]⟩
    · exact .inr (by rw [el, mul_zero])
  · exact .inr (by rw [w568829, zero_mul])

theorem w972676 {K L : Type} [Finite K] [Finite L] (a : K → ℝ) (b : L → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ l, 0 ≤ b l) : ⨆ q : K ⊕ L, Sum.elim a b q = max (⨆ k, a k) (⨆ l, b l) := by
  refine v574921 _ (fun q => by cases q <;> simp [ha, hb]) (fun q => ?_) ?_
  · cases q with
    | inl k => exact (v304917 a k).trans (le_max_left _ _)
    | inr l => exact (v304917 b l).trans (le_max_right _ _)
  · rcases le_total (⨆ k, a k) (⨆ l, b l) with h | h
    · rw [max_eq_right h]
      rcases w828648 b with ⟨l, e⟩ | e
      · exact .inl ⟨.inr l, e⟩
      · exact .inr e
    · rw [max_eq_left h]
      rcases w828648 a with ⟨k, e⟩ | e
      · exact .inl ⟨.inl k, e⟩
      · exact .inr e

theorem v641430 {ι : Type} [Finite ι] {K : ι → Type} [∀ i, Finite (K i)] (g : ∀ i, K i → ℝ)
    (hg : ∀ i k, 0 ≤ g i k) : ⨆ q : Σ i, K i, g q.1 q.2 = ⨆ i, ⨆ k, g i k := by
  refine v574921 _ (fun q => hg _ _) (fun q => (v304917 (g q.1) q.2).trans (v304917 (fun i => ⨆ k, g i k) q.1)) ?_
  rcases w828648 (fun i => ⨆ k, g i k) with ⟨i, e⟩ | e
  · rcases w828648 (g i) with ⟨k, e'⟩ | e'
    · exact .inl ⟨⟨i, k⟩, e'.trans e⟩
    · exact .inr (e.symm.trans e')
  · exact .inr e

theorem w129400 {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Finite (K i)] (g : ∀ i, K i → ℝ)
    (hg : ∀ i k, 0 ≤ g i k) : ⨆ h : (∀ i, K i), ∏ i, g i (h i) = ∏ i, ⨆ k, g i k := by
  refine v574921 _ (fun h => Finset.prod_nonneg fun i _ => hg _ _)
    (fun h => Finset.prod_le_prod₀ (fun i _ => hg _ _) fun i _ => v304917 (g i) (h i)) ?_
  by_cases w264725 : ∀ i, ∃ k, g i k = ⨆ k, g i k
  · choose h hh using w264725
    exact .inl ⟨h, Finset.prod_congr rfl fun i _ => hh i⟩
  · obtain ⟨i, hi⟩ := not_forall.1 w264725
    simp only [not_exists] at hi
    rcases w828648 (g i) with ⟨k, e⟩ | e
    · exact absurd e (hi k)
    · exact .inr (Finset.prod_eq_zero (Finset.mem_univ i) e)

theorem w430749 {p : Prop} {A : p → Type} [∀ h, Finite (A h)] (g : ∀ h, A h → ℝ) (hg : ∀ h k, 0 ≤ g h k)
    (h : p) : ⨆ x : (Σ' h, A h), g x.1 x.2 = ⨆ k, g h k := by
  refine v574921 _ (fun x => hg _ _) (fun x => v304917 (g h) x.2) ?_
  rcases w828648 (g h) with ⟨k, e⟩ | e
  · exact .inl ⟨⟨h, k⟩, e⟩
  · exact .inr e

theorem w372071 {p : Prop} {A : p → Type} (g : ∀ h, A h → ℝ) (h : ¬p) :
    ⨆ x : (Σ' h, A h), g x.1 x.2 = 0 := by
  have : IsEmpty (Σ' h, A h) := ⟨fun x => h x.1⟩
  exact Real.iSup_of_isEmpty _

theorem w793389 {K k : Type} [Finite K] [Field k] (v : AbsoluteValue k ℝ) (T : K → k) (h : T ≠ 0) :
    0 < ⨆ j, v (T j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (v.pos_iff.2 hj) (v304917 (fun j => v (T j)) j)

theorem w428060 {K k : Type} [Field k] (v : AbsoluteValue k ℝ) : ⨆ _j : K, v (0 : k) = 0 := by
  simp

theorem v720834 {ι : Type} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ⨅ i, g i = (∏ i, g i) * (⨆ i, ∏ j ∈ Finset.univ.erase i, g j)⁻¹ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iInf_of_isEmpty, Real.iSup_of_isEmpty, inv_zero, mul_zero]
  by_cases hz : ∃ i, g i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    exact le_antisymm (hi ▸ ciInf_le (Set.finite_range g).bddBelow i) (Real.iInf_nonneg hg)
  simp only [not_exists] at hz
  have hp : ∀ i, 0 < g i := fun i => lt_of_le_of_ne (hg i) (Ne.symm (hz i))
  obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite (f := g)
  have hP : 0 < ∏ i, g i := Finset.prod_pos fun i _ => hp i
  have he : ∀ i, ∏ j ∈ Finset.univ.erase i, g j = (∏ j, g j) / g i := fun i => by
    rw [eq_div_iff (hz i), Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hs : ⨆ i, ∏ j ∈ Finset.univ.erase i, g j = (∏ j, g j) / g i₀ := by
    simp only [he]
    refine v574921 _ (fun i => (div_pos hP (hp i)).le) (fun i => ?_) (.inl ⟨i₀, rfl⟩)
    refine div_le_div_of_nonneg_left hP.le (hp i₀) ?_
    rw [e₀]
    exact ciInf_le (Set.finite_range g).bddBelow i
  rw [hs, ← e₀]
  field_simp

end w160567
end w439130.w618655
