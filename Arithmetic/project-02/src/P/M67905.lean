module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w883088
open Module

private theorem w846343 {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

private theorem w190846 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (w573381 : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v w573381 (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

variable {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M] [Algebra L M]
  [IsScalarTower E L M]

theorem w973886 {σ : Type} [Fintype σ] [DecidableEq σ] {y : σ → L} (hy : IsTranscendenceBasis E y)
    (v : σ → Derivation E L L) (w573381 : ∀ i j, v i (y j) = if i = j then 1 else 0) (D : Derivation E M M) (f : L) :
    D (algebraMap L M f) = ∑ i, D (algebraMap L M (y i)) * algebraMap L M (v i f) := by
  have w579418 : D.compAlgebraMap L - ∑ i, D (algebraMap L M (y i)) • (Algebra.linearMap L M).compDer (v i) = 0 := by
    ext f
    rw [Derivation.zero_apply]
    refine w671996.w715105 _ ?_ (hy.isAlgebraic_field.isAlgebraic f)
    rintro _ ⟨j, rfl⟩
    simp [Derivation.compAlgebraMap_apply, w573381]
  have := congrArg (fun d : Derivation E L M => d f) w579418
  simpa [Derivation.compAlgebraMap_apply, sub_eq_zero] using this

theorem w217085 {n : Type} [Finite n] {ξ : n → L} (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L)) (hW : Function.Injective W) (u : Fin r → Fin g → E)
    (hu : ∀ D, (fun a => algebraMap L M (W D a)) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (u j a))) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := w671996.w741882 (C := L) hξ
  obtain ⟨b, -⟩ := w671996.w996701 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, w217862⟩ := w671996.w131125 (LinearMap.range W)
  have htm : t ≤ m := by
    refine w190846 (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [w217862 _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have w670618 : m ≤ r := by
    refine w190846 (K := M) (v := fun s a => algebraMap L M (e s a))
      (w846343 (σ := σ) fun s s' => ?_) (fun j a => algebraMap E M (u j a)) fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hu D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans w670618

theorem w097373 {n : Type} [Finite n] {ξ : n → L} (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L)) (u : Fin r → Fin g → E) (hu : LinearIndependent E u)
    (hmem : ∀ j, (fun a => algebraMap E L (u j a)) ∈ LinearMap.range W) : (r : Cardinal) ≤ Algebra.trdeg E L := by
  classical
  obtain ⟨t, y, hy⟩ := w671996.w741882 (C := L) hξ
  obtain ⟨b, -⟩ := w671996.w996701 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, w217862⟩ := w671996.w131125 (Submodule.span E (Set.range u))
  have hrm : r ≤ m := w190846 hu e fun j => by
    rw [w217862 _ (Submodule.subset_span ⟨j, rfl⟩)]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hφ : ∀ x ∈ Submodule.span E (Set.range u), (fun a => algebraMap E L (x a)) ∈ LinearMap.range W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hmem j
    | zero =>
      convert (LinearMap.range W).zero_mem using 1
      funext a
      simp
    | add x x' _ _ hx hx' =>
      convert (LinearMap.range W).add_mem hx hx' using 1
      funext a
      simp
    | smul c x _ hx =>
      convert (LinearMap.range W).smul_mem (algebraMap E L c) hx using 1
      funext a
      simp [Algebra.smul_def]
  have hmt : m ≤ t := by
    refine w190846 (K := L) (v := fun s a => algebraMap E L (e s a))
      (w846343 (σ := σ) fun s s' => ?_) (fun i => W (b i)) fun s => ?_
    · show algebraMap E L (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := hφ _ (he s)
      show (fun a => algebraMap E L (e s a)) ∈ _
      rw [← hD]
      have := Submodule.mem_map_of_mem (f := W) (b.mem_span D)
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast hrm.trans hmt

end w387988.w430892.w883088
