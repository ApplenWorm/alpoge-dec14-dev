import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w201278 {F K E σ : Type} [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E]
    [Algebra F E] [IsScalarTower F K E] [Finite σ] {a : σ → E} (ha : AlgebraicIndependent F a) (t : Set σ)
    (h : ∀ i, a i ∈ Algebra.adjoin K (range fun j : ↥tᶜ => a j)) : Cardinal.mk t ≤ Algebra.trdeg F K := by
  set L := Algebra.adjoin K (range fun j : ↥tᶜ => a j) with hL
  have h1 : AlgebraicIndependent F (fun i => (⟨a i, h i⟩ : L)) :=
    AlgebraicIndependent.of_comp (L.val.restrictScalars F) ha
  have h2 := h1.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg K L ≤ Cardinal.mk ↥tᶜ := by
    have hr : L = (MvPolynomial.aeval (R := K) fun j : ↥tᶜ => a j).range := by
      rw [hL, Algebra.adjoin_range_eq_range_aeval]
    have := trdeg_le_of_surjective (MvPolynomial.aeval (R := K) fun j : ↥tᶜ => a j).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at this
    rw [hr]
    exact this
  rw [← trdeg_add_eq F K (A := L), ← Cardinal.mk_sum_compl t] at h2
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite ↥tᶜ)).1
    (h2.trans (add_le_add le_rfl h3))

def w729542 {ι V : Type} [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (p : ℂ →+ ℂ) : V →+ V :=
  (e.repr.symm.toAddEquiv.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom p)).comp
    e.repr.toAddEquiv.toAddMonoidHom

theorem w123006 {ι V : Type} [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) {K₀ : Subfield ℂ}
    {K₁ : IntermediateField K₀ ℂ} (p : ℂ →ₗ[K₁] ℂ) {w : V} (hw : ∀ i, e.repr w i ∈ K₁) (z : ℂ) :
    w729542 e p.toAddMonoidHom (z • w) = p z • w := by
  apply e.repr.injective
  ext i
  have := p.map_smul (⟨_, hw i⟩ : K₁) z
  simp only [IntermediateField.smul_def, smul_eq_mul] at this
  simp [w729542, mul_comm z, this, mul_comm (p z)]

theorem w759832 {ι V τ : Type} [Fintype τ] [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V)
    {K₀ : Subfield ℂ} {K₁ : IntermediateField K₀ ℂ} {W : Set V} (hW : ∀ w ∈ W, ∀ i, e.repr w i ∈ K₁)
    (b : Module.Basis τ ℂ (V ⧸ Submodule.span ℂ W)) (n : τ → ι)
    (hb : ∀ i, b i = (Submodule.span ℂ W).mkQ (e (n i))) (j : ι) (i : τ) :
    b.repr ((Submodule.span ℂ W).mkQ (e j)) i ∈ K₁ := by
  classical
  obtain ⟨g, hg⟩ := (Algebra.linearMap K₁ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K₁ ℂ).injective)
  set p : ℂ →ₗ[K₁] ℂ := (Algebra.linearMap K₁ ℂ).comp g with hp
  have p1 : p 1 = 1 := by
    have := LinearMap.congr_fun hg 1
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] at this
    simp [hp, this]
  have he : ∀ l m, e.repr (e l) m ∈ K₁ := fun l m => by
    rw [e.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have hU : ∀ y ∈ Submodule.span ℂ W, ∀ z : ℂ, w729542 e p.toAddMonoidHom (z • y) ∈ Submodule.span ℂ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      intro z
      rw [w123006 e p (hW w hw)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
    | zero => simp
    | add x y _ _ hx hy =>
      intro z
      rw [smul_add, map_add]
      exact add_mem (hx z) (hy z)
    | smul c x _ hx =>
      intro z
      rw [smul_smul]
      exact hx _
  set m := b.repr ((Submodule.span ℂ W).mkQ (e j)) with hm
  have h1 : (1 : ℂ) • e j - ∑ l, m l • e (n l) ∈ Submodule.span ℂ W := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simp only [one_smul, map_sub, map_sum, map_smul, ← hb, hm, b.sum_repr, sub_self]
  have h2 := hU _ h1 1
  rw [one_smul, map_sub, map_sum, w123006 e p (he j), p1, one_smul] at h2
  simp only [w123006 e p (he _)] at h2
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply] at h2
  simp only [map_sub, map_sum, map_smul, ← hb, sub_eq_zero] at h2
  have h3 : m i = p (m i) := by
    conv_lhs => rw [hm, h2]
    simp [Finsupp.single_apply]
  rw [h3]
  exact (g (m i)).2

theorem w813679 : w615724 := by
  intro ι V _ _ e K₀ K₁ W s i₀ a c ha hW hc hrank htop w573381
  classical
  set q := (Submodule.span ℂ W).mkQ with hq
  set v : s → V ⧸ Submodule.span ℂ W := fun i => q (e i) with w826706
  obtain ⟨t, -, -, w477261, hli⟩ := exists_linearIndepOn_extension (K := ℂ) (v := v) (s := ∅) (t := univ)
    (linearIndepOn_empty _ _) (empty_subset _)
  have w578022 : ⊤ ≤ Submodule.span ℂ (range fun i : t => v i) := by
    rw [← (Submodule.map_mkQ_eq_top _ _).2 htop, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    have := w477261 ⟨⟨i, hi⟩, mem_univ _, rfl⟩
    rwa [image_eq_range] at this
  let b : Module.Basis t ℂ (V ⧸ Submodule.span ℂ W) := Module.Basis.mk hli w578022
  have hb : ∀ i : t, b i = q (e i) := fun i => Module.Basis.mk_apply _ _ _
  have hK := w759832 e hW b (fun i => i) hb
  refine absurd ((hc.trans_le hrank).trans_le ?_) (lt_irrefl _)
  rw [← b.mk_eq_rank'']
  refine w201278 ha t fun i => ?_
  by_cases hi : i ∈ t
  swap
  · exact Algebra.subset_adjoin ⟨⟨i, hi⟩, rfl⟩
  have h0 : q (e i₀ + ∑ i : s, a i • e i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 w573381
  have h1 := congrArg (fun y => b.repr y ⟨i, hi⟩) h0
  simp only [map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hb ⟨i, hi⟩, b.repr_self, Finsupp.single_eq_same,
    mul_one] at h1
  have hmem : ∀ j, b.repr (q (e j)) ⟨i, hi⟩ ∈ Algebra.adjoin K₁ (range fun j : ↥tᶜ => a j) := fun j =>
    Subalgebra.algebraMap_mem _ (⟨_, hK j ⟨i, hi⟩⟩ : K₁)
  have h2 : a i = -b.repr (q (e i₀)) ⟨i, hi⟩ - ∑ j ∈ Finset.univ.erase i, a j * b.repr (q (e j)) ⟨i, hi⟩ := by
    linear_combination h1
  rw [h2]
  refine sub_mem (neg_mem (hmem _)) (sum_mem fun j hj => ?_)
  by_cases w268762 : j ∈ t
  · rw [← hb ⟨j, w268762⟩, b.repr_self, Finsupp.single_eq_of_ne, mul_zero]
    · exact zero_mem _
    · exact fun h => (Finset.mem_erase.1 hj).1 (congrArg Subtype.val h).symm
  · exact mul_mem (Algebra.subset_adjoin ⟨⟨j, w268762⟩, rfl⟩) (hmem _)

end w439130.w705092.w742786
