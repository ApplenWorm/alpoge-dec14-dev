import P.M16209

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped Classical

namespace w216493

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem w503387 (E : X →ₗ[k] Y) (W : Submodule k Y) [FiniteDimensional k W]
    (h : LinearMap.range E ≤ W) : w989995 E :=
  Submodule.finiteDimensional_of_le h

theorem w323883 (E : X →ₗ[k] Y) : w989995 E ↔ FiniteDimensional k (LinearMap.range E) := Iff.rfl

theorem w182458 (E : End k X) (W : Submodule k X) [FiniteDimensional k W] (h : LinearMap.range E ≤ W) :
    w555425 E = LinearMap.trace k W (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) := by
  have : FiniteDimensional k (LinearMap.range E) := Submodule.finiteDimensional_of_le h
  let ι : LinearMap.range E →ₗ[k] W := Submodule.inclusion h
  let π : W →ₗ[k] LinearMap.range E := E.rangeRestrict ∘ₗ W.subtype
  have h1 : (E.restrict fun x _ => LinearMap.mem_range_self E x) = π ∘ₗ ι := by
    ext x; rfl
  have h2 : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) = ι ∘ₗ π := by
    ext x; rfl
  unfold w555425
  rw [h1, h2, LinearMap.trace_comp_comm']

theorem w745201 {R : Type} [AddCommGroup R] [Module k R] [FiniteDimensional k R]
    (f : R →ₗ[k] X) (g : X →ₗ[k] R) : w555425 (f ∘ₗ g) = LinearMap.trace k R (g ∘ₗ f) := by
  have hle : LinearMap.range (f ∘ₗ g) ≤ LinearMap.range f := LinearMap.range_comp_le_range g f
  rw [w182458 _ (LinearMap.range f) hle]
  let f' : R →ₗ[k] LinearMap.range f := f.rangeRestrict
  let g' : LinearMap.range f →ₗ[k] R := g ∘ₗ (LinearMap.range f).subtype
  have h1 : ((f ∘ₗ g).restrict fun x _ => hle (LinearMap.mem_range_self (f ∘ₗ g) x)) = f' ∘ₗ g' := by
    ext x; rfl
  rw [h1, LinearMap.trace_comp_comm']
  rfl


theorem w411816 {ι : Type} [Fintype ι] (q : ι → X) (m : ι → ι → k) (E : End k X)
    (hq : LinearIndependent k q) (hE : ∀ f, E f ∈ Submodule.span k (Set.range q))
    (hm : ∀ i, E (q i) = ∑ j, m i j • q j) : w989995 E ∧ w555425 E = ∑ i, m i i := by
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  have h : LinearMap.range E ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩; exact hE f
  refine ⟨w503387 E _ h, ?_⟩
  rw [w182458 E _ h]
  let b := Basis.span hq
  rw [LinearMap.trace_eq_matrix_trace k b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) (b i) = ∑ j, m i j • b j := by
    apply Subtype.ext
    simp [b, hm]
  rw [this, b.repr_sum_self]

end w216493

open w216493 in
theorem w499360 : w857030 := by
  intro k A V _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E E' hE w745764
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := w745764
    refine ⟨w503387 _ (LinearMap.range E ⊔ LinearMap.range E') ?_,
      w503387 _ (LinearMap.range E ⊔ LinearMap.range E') ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
  · intro W _ _ E E' h
    rcases h with h | h
    · have : FiniteDimensional k (LinearMap.range E) := h
      refine w503387 _ (LinearMap.range (E' ∘ₗ (LinearMap.range E).subtype)) ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨E x, LinearMap.mem_range_self E x⟩, rfl⟩
    · have : FiniteDimensional k (LinearMap.range E') := h
      exact w503387 _ (LinearMap.range E') (LinearMap.range_comp_le_range E E')
  · intro E E' a hE w745764
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := w745764
    have h1 : LinearMap.range E ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_left
    have h2 : LinearMap.range E' ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_right
    have h3 : LinearMap.range (E + E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h4 : LinearMap.range (E - E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h5 : LinearMap.range (a • E) ≤ LinearMap.range E := by
      rintro _ ⟨x, rfl⟩
      exact ⟨a • x, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [w182458 _ _ h3, w182458 E _ h1, w182458 E' _ h2, ← map_add]
      congr 1
    · rw [w182458 _ _ h4, w182458 E _ h1, w182458 E' _ h2, ← map_sub]
      congr 1
    · rw [w182458 _ _ h5, w182458 E _ le_rfl, ← smul_eq_mul, ← map_smul]
      congr 1
  · intro u v hu
    have : FiniteDimensional k (LinearMap.range u) := hu
    have e1 : u ∘ₗ v = (LinearMap.range u).subtype ∘ₗ (u.rangeRestrict ∘ₗ v) := by ext; rfl
    have e2 : v ∘ₗ u = (v ∘ₗ (LinearMap.range u).subtype) ∘ₗ u.rangeRestrict := by ext; rfl
    rw [e1, e2, w745201, w745201]
    rfl
  · intro r q m E hq hE hm
    obtain ⟨h1, h2⟩ := w411816 q m E hq hE hm
    exact ⟨h1, h2⟩
  · intro I s E hE
    let q : s → (I →₀ k) := fun x => Finsupp.single x.1 1
    have hq : LinearIndependent k q :=
      (Finsupp.linearIndependent_single_one k I).comp _ Subtype.val_injective
    have w217862 : ∀ f : I →₀ k, f.support ⊆ s → f ∈ Submodule.span k (Set.range q) := by
      intro f hf
      rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    have w354342 : ∀ f : I →₀ k, f.support ⊆ s → f = ∑ y : s, f y • q y := by
      intro f hf
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [q]
    obtain ⟨h1, h2⟩ := w411816 q (fun x y => E (q x) y) E hq (fun f => w217862 _ (hE f))
      (fun x => w354342 _ (hE _))
    refine ⟨h1, ?_⟩
    rw [h2, ← Finset.sum_coe_sort s]

end w439130.w902588.v581810
