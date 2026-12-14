import P.M22992

noncomputable section

namespace w439130.w902588.v819083

open Module IntermediateField Polynomial w439130.w902588 w308347

theorem w395213 : w568664 := by
  intro w537204 form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, w450238⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, w592256, w795580⟩ := canon g hg Ω F hG
  have := hG.w482450
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (w537204.w482450.w438562 Ω F t₀ fun c hc => w592256 (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (w723120 hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have w935669 : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have w728969 : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (w935669 μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := v259755 hU hind ht₀ w592256 L (p (Fin.last n)) i.toRingHom (hpi _) w935669 w728969
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans w795580⟩
  intro halg
  let : Algebra (w265185 Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (w265185 Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (w265185 Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have w384496 : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let w201609 := w971464 ℂ R K fun c => by rw [← i.commutes]; exact hR _ (w384496 _)
  have w203848 : ∀ μ, i μ ∈ w201609 := fun μ => hR _ (w384496 μ)
  have w557215 : ∀ l, p l ⟨t₀, ht₀⟩ ∈ w201609 → ∀ u, p l u ∈ w201609 := fun l ht u =>
    w571688 hU hind ht₀ w592256 w201609.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) w203848 ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ w201609 := fun l =>
    w557215 _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have w274997 : L ≤ w201609 := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact w203848 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ w201609 := by
    obtain ⟨Q, w307765, hQ⟩ := halg
    refine w037219 (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr w307765) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact w274997 (Q.coeff m).2
  have w280708 : w201609 = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact w203848 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact w557215 _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (w280708 ▸ IntermediateField.mem_top : x ∈ w201609)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (w265185 Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (w265185 Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (w265185 Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (w265185 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (w265185 Ω F)).injective
  have : FaithfulSMul (w265185 Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (w265185 Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (w265185 Ω F) (A := K)
  rw [w450238] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end w439130.w902588.v819083
