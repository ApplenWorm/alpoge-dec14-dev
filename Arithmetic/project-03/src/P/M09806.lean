module
public import P.M88073

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w555590

private theorem w867780 {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

private theorem w789448 {κ : Type} {g : ℕ} (U : Fin g → κ) : (Set.range U).encard ≤ g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

private theorem w326151 {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

private theorem v144617 {κ : Type} [Field κ] (K : Subfield κ) (s : Set κ) (R : Type) [CommRing R] [Algebra R κ]
    (hinj : Function.Injective (algebraMap R κ)) (hR : ∀ r, algebraMap R κ r ∈ IntermediateField.adjoin K s)
    {x : κ} (hx : IsAlgebraic R x) : x ∈ (AlgebraicIndependent.matroid K κ).closure s := by
  classical
  let w427199 := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, w708935⟩ := AlgebraicIndependent.matroid_isFlat_iff.mp (w427199.isFlat_closure (X := s))
  have hC : ∀ y, y ∈ S ↔ y ∈ w427199.closure s := fun y => by rw [← hS]; rfl
  have inv_mem : ∀ y ∈ S, y⁻¹ ∈ S := fun y hy =>
    (hC _).2 (w708935 _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨y, hy⟩ : S))))
  let L : IntermediateField K κ := { S with inv_mem' := fun y hy => inv_mem y hy }
  have hsL : s ⊆ L := fun y hy => (hC y).2 (w427199.subset_closure s (by simp [w427199]) hy)
  have hle : IntermediateField.adjoin K s ≤ L := IntermediateField.adjoin_le_iff.mpr hsL
  let φ : R →+* S := (algebraMap R κ).codRestrict S (fun r => hle (hR r))
  exact w708935 x (w867780 φ (fun a b e => hinj (congrArg Subtype.val e)) (fun _ => rfl) hx)

public theorem w149182 : w205793 := by
  intro κ _ K K' g T U w854993 hU hT halg
  classical
  let w427199 := AlgebraicIndependent.matroid K κ
  let w880135 := AlgebraicIndependent.matroid K' κ
  have w969483 : w427199.Indep (Set.range U) := AlgebraicIndependent.matroid_indep_iff.mpr hU.to_subtype_range
  have hUT : Set.range U ⊆ w427199.closure (Set.range T) := by
    rintro _ ⟨j, rfl⟩
    exact v144617 K _ _ (algebraMap (IntermediateField.adjoin K (Set.range T)) κ).injective (fun r => r.2)
      (halg j)
  have hTU : Set.range T ⊆ w427199.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hnot : T i ∉ Set.range U := fun h => hi (w427199.subset_closure _ (by simp [w427199]) h)
    have hind : w427199.Indep (insert (T i) (Set.range U)) :=
      (w969483.insert_indep_iff_of_notMem hnot).mpr ⟨by simp [w427199], hi⟩
    have hsub : insert (T i) (Set.range U) ⊆ w427199.closure (Set.range T) :=
      Set.insert_subset (w427199.subset_closure _ (by simp [w427199]) ⟨i, rfl⟩) hUT
    have h1 := w427199.eRk_mono hsub
    rw [hind.eRk_eq_encard, Set.encard_insert_of_notMem hnot, w326151 U hU.injective,
      Matroid.eRk_closure_eq] at h1
    have h2 : ((g + 1 : ℕ) : ℕ∞) ≤ g := by
      exact_mod_cast h1.trans ((w427199.eRk_le_encard (Set.range T)).trans (w789448 T))
    exact absurd (by exact_mod_cast h2 : g + 1 ≤ g) (by omega)
  have w750404 : Set.range T ⊆ w880135.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    have hx : IsAlgebraic (Algebra.adjoin K (Set.range U)) (T i) := by
      have h := hTU ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h
      exact h
    refine v144617 K' _ _ Subtype.val_injective (fun r => ?_) hx
    have hr : (r : κ) ∈ (Algebra.adjoin K (Set.range U)).toSubring := r.2
    rw [Algebra.adjoin_eq_ring_closure] at hr
    refine (Subring.closure_le (t := (IntermediateField.adjoin K' (Set.range U)).toSubalgebra.toSubring)).mpr
      ?_ hr
    rintro _ (⟨k, rfl⟩ | hy)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K' (Set.range U)) (⟨k.1, w854993 k.2⟩ : K')
    · exact IntermediateField.subset_adjoin _ _ hy
  have hTi : w880135.Indep (Set.range T) := AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range
  have h1 := w880135.eRk_mono w750404
  rw [hTi.eRk_eq_encard, w326151 T hT.injective, Matroid.eRk_closure_eq] at h1
  have hind : w880135.Indep (Set.range U) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U), w326151 U hU.injective]
    exact le_antisymm ((w880135.eRk_le_encard _).trans (w789448 U)) h1
  exact (algebraicIndependent_subtype_range hU.injective).mp (AlgebraicIndependent.matroid_indep_iff.mp hind)

end w439130.w611278.w561494.w555590
