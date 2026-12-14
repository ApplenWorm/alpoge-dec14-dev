import P.M55303

noncomputable section
namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry IntermediateField v861911

private theorem w867373 {L Ω : Type} [Field L] [Field Ω] {f g : L →+* Ω} (h : f.fieldRange = g.fieldRange) :
    ∃ e : L ≃+* L, ∀ x, g (e x) = f x :=
  ⟨(f.rangeRestrictFieldEquiv.trans (.subfieldCongr h)).trans g.rangeRestrictFieldEquiv.symm,
    fun _ => congrArg Subtype.val (g.rangeRestrictFieldEquiv.apply_symm_apply _)⟩

open Polynomial in
private theorem w986784 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x : Ω} (h : Transcendental K x)
    {G : MvPolynomial (Fin 2) K} (hG : G ≠ 0) : {y | MvPolynomial.aeval ![x, y] G = 0}.Finite := by
  have i : AlgebraicIndependent K ![C x, (.X : Polynomial Ω)] := by
    have t : Transcendental K (C x) := (transcendental_algebraMap_iff C_injective).2 h
    convert (((algebraicIndependent_singleton_iff (x := fun _ => C x) ()).2 t).sumElim_of_tower (S := Ω)
      (by rintro _ ⟨_, rfl⟩; exact ⟨x, rfl⟩) ((algebraicIndependent_singleton_iff (x := fun _ => .X) ()).2
        (transcendental_X Ω))).comp ![.inr (), .inl ()] (by decide)
    exact List.ofFn_injective rfl
  refine (finite_setOfPred_isRoot (mt (i.eq_zero_of_aeval_eq_zero G) hG)).subset fun y hy => ?_
  refine (MvPolynomial.comp_aeval_apply _ ((aeval y).restrictScalars K) G).trans (Eq.trans ?_ hy)
  congr 2
  ext j
  fin_cases j <;> simp

theorem w635417 : w515188 := fun b s K L _ _ _ _ _ k α N z G hα hz t hG => by
  obtain ⟨σ, inj, hσ⟩ := s K k α hα
  have t' := (transcendental_algebraMap_iff (algebraMap L (AlgebraicClosure L)).injective).2 t
  choose ψ c h0 using fun i => b.w909936 K L K _ (σ i) (z 0) _ t (((b.w220881 K L N z G).2 0 t).2 hz).1 t'
  replace c (i a) : ψ i (algebraMap K L a) = algebraMap K _ (σ i a) := RingHom.congr_fun (c i) a
  have r (i) : MvPolynomial.aeval ![algebraMap L _ (z 0), ψ i (z 1)] G = 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', c, hσ i _ (hG _), h0] using
      (congrArg (ψ i) hz.2.2.1).trans (map_zero _)
  have := (w986784 t' hz.2.1).to_subtype
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber fun i =>
    (⟨ψ i (z 1), r i⟩ : {y | MvPolynomial.aeval ![algebraMap L (AlgebraicClosure L) (z 0), y] G = 0})
  let ν := @Infinite.natEmbedding _ hy
  have le (i l) : (ψ (ν i)).fieldRange ≤ (ψ (ν l)).fieldRange := by
    rintro _ ⟨x, rfl⟩
    refine (Subfield.closure_le (t := (ψ (ν l)).fieldRange.comap (ψ (ν i)))).2 ?_
      (hz.1 ▸ mem_top : x ∈ adjoin K (Set.range z))
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨algebraMap K L ((σ (ν l)).symm (σ (ν i) a)), by simp [c]⟩
    · refine ⟨z j, ?_⟩
      fin_cases j
      exacts [(h0 _).trans (h0 _).symm, congrArg Subtype.val ((ν l).2.trans (ν i).2.symm)]
  choose e he using fun i => w867373 (le_antisymm (le i 0) (le 0 i))
  refine ⟨fun i => (σ (ν i)).trans (σ (ν 0)).symm, e,
    fun i l h => ν.injective (Subtype.ext (inj ((σ _).symm.injective h))),
    fun i => ⟨fun a ha => (σ (ν 0)).injective (by simp [hσ _ a ha]), (ψ (ν 0)).injective (by rw [he, h0, h0]),
      fun a => (ψ (ν 0)).injective (by simp [he, c])⟩⟩

end w439130.w285463.v296206
