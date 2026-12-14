module
public import P.M48503
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

noncomputable section
namespace w387988.w430892.w651656

theorem w625999 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (s s' : Set Ω)
    (h : ∀ a ∈ s', IsAlgebraic (IntermediateField.adjoin E s) a) {x : Ω}
    (hx : IsAlgebraic (IntermediateField.adjoin E s') x) : IsAlgebraic (IntermediateField.adjoin E s) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at hx ⊢
  exact hx.adjoin_of_forall_isAlgebraic fun a ha => IntermediateField.isAlgebraic_adjoin_iff.1 (h a ha.1)

private theorem w386349 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {s : Set Ω} {a : Ω}
    (ha : a ∈ s) : IsAlgebraic (IntermediateField.adjoin E s) a :=
  isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin E s ha⟩ : IntermediateField.adjoin E s)

theorem w149056 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {α γ n : Type} [Fintype α] [Fintype γ]
    [Fintype n] [DecidableEq n] (x : α → Ω) (z : n → Ω) (T₀ : Finset n) (y : γ → Ω)
    (hx : AlgebraicIndependent E x) (hy : AlgebraicIndependent E y)
    (hyz : ∀ c, IsAlgebraic (IntermediateField.adjoin E (Set.range x ∪ z '' ↑T₀)) (y c)) :
    ∃ t ⊆ T₀, AlgebraicIndependent E (Sum.elim x fun s : t => z s) ∧
      (∀ a : Ω, IsAlgebraic (IntermediateField.adjoin E (Set.range x ∪ z '' ↑T₀)) a →
        IsAlgebraic (IntermediateField.adjoin E (Set.range (Sum.elim x fun s : t => z s))) a) ∧
      Fintype.card γ ≤ Fintype.card α + t.card := by
  classical
  set F : α ⊕ n → Ω := Sum.elim x z
  let S : Finset n → Set (α ⊕ n) := fun t => Set.range Sum.inl ∪ Sum.inr '' (t : Set n)
  have hS0 : AlgebraicIndepOn E F (S ∅) := by
    have e := (algebraicIndependent_equiv (Equiv.ofInjective (Sum.inl : α → α ⊕ n) Sum.inl_injective)
      (f := fun i : Set.range (Sum.inl : α → α ⊕ n) => F i)).1 (by convert hx using 1; funext a; rfl)
    rw [show S ∅ = Set.range Sum.inl by simp [S]]
    exact e
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image
    (T₀.powerset.filter fun t => AlgebraicIndepOn E F (S t)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, hS0⟩⟩
  obtain ⟨htT, hti⟩ := Finset.mem_filter.1 ht
  rw [Finset.mem_powerset] at htT
  have himage : F '' S t = Set.range (Sum.elim x fun s : t => z s) := by
    rw [Set.Sum.elim_range, Set.image_union, ← Set.range_comp, ← Set.image_comp]
    congr 1
    ext w; simp [F]
  have halg : ∀ s ∈ T₀, IsAlgebraic (Algebra.adjoin E (F '' S t)) (z s) := by
    intro s hs
    by_contra w592256
    by_cases hst : s ∈ t
    · exact w592256 (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨Sum.inr s, Or.inr ⟨s, hst, rfl⟩, rfl⟩⟩ :
        Algebra.adjoin E (F '' S t)))
    · have w627888 := hti.insert (i := Sum.inr s) w592256
      have w691372 : insert (Sum.inr s) (S t) = S (insert s t) := by
        ext w; rcases w with a | u <;> simp [S]
      rw [w691372] at w627888
      have := hmax (insert s t) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hs htT), w627888⟩)
      rw [Finset.card_insert_of_notMem hst] at this
      omega
  have hind : AlgebraicIndependent E (Sum.elim x fun s : t => z s) := by
    let f : α ⊕ t → S t := Sum.elim (fun a => ⟨Sum.inl a, Or.inl ⟨a, rfl⟩⟩)
      (fun s => ⟨Sum.inr s, Or.inr ⟨s, s.2, rfl⟩⟩)
    have hf : Function.Injective f := by
      rintro (a | a) (b | b) h
      · have h' : (Sum.inl a : α ⊕ n) = Sum.inl b := congrArg Subtype.val h
        rw [Sum.inl_injective h']
      · have h' : (Sum.inl a : α ⊕ n) = Sum.inr b := congrArg Subtype.val h
        exact absurd h' Sum.inl_ne_inr
      · have h' : (Sum.inr a : α ⊕ n) = Sum.inl b := congrArg Subtype.val h
        exact absurd h' Sum.inr_ne_inl
      · have h' : (Sum.inr (a : n) : α ⊕ n) = Sum.inr b := congrArg Subtype.val h
        rw [Subtype.ext (Sum.inr_injective h')]
    have := hti.comp f hf
    convert this using 1
    funext i; rcases i with a | s <;> rfl
  have w257393 : ∀ a : Ω, IsAlgebraic (IntermediateField.adjoin E (Set.range x ∪ z '' ↑T₀)) a →
      IsAlgebraic (IntermediateField.adjoin E (Set.range (Sum.elim x fun s : t => z s))) a := by
    intro a ha
    refine w625999 _ _ (fun w hw => ?_) ha
    rcases hw with ⟨b, rfl⟩ | ⟨s, hs, rfl⟩
    · exact w386349 ⟨Sum.inl b, rfl⟩
    · rw [IntermediateField.isAlgebraic_adjoin_iff, ← himage]
      exact halg s hs
  refine ⟨t, htT, hind, w257393, ?_⟩
  let M := AlgebraicIndependent.matroid E Ω
  have hI : M.Indep (Set.range y) := AlgebraicIndependent.matroid_indep_iff.2 hy.to_subtype_range
  have hsub : Set.range y ⊆ M.closure (Set.range (Sum.elim x fun s : t => z s)) := by
    rintro _ ⟨c, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (Subalgebra.mem_algebraicClosure _ _).2 (IntermediateField.isAlgebraic_adjoin_iff.1 (w257393 _ (hyz c)))
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (M.eRk_le_encard _)
  rw [hy.injective.encard_range] at h2
  have h3 : (Set.range (Sum.elim x fun s : t => z s)).encard ≤ ENat.card (α ⊕ t) := by
    rw [← Set.image_univ, ← Set.encard_univ]; exact Set.encard_image_le _ _
  have h4 := h2.trans h3
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_coe] at h4
  exact_mod_cast h4

end w387988.w430892.w651656
