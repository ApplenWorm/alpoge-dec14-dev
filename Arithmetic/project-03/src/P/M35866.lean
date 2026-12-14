module
public import P.M49041
public import P.M01003

noncomputable section
namespace w439130.w611278.w681870
open NumberField Module

public theorem w898377 : w654503 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have w365541 : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.w876779 L'' E'' = m.w876779 L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [w219925.w876779, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      w765773 (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          w765773 (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact w654503.w134526 (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have w127870 : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      v133500 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (w170831 L'' (𝓞 L'') (m'.w876779 L'' E''))) →
      v133500 K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (w170831 L'' (𝓞 L'') (m.w876779 L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, w525059, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [w365541 L'' E'' w525059] at this
    exact hPQ _ _ this
  have w974735 : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      v133500 K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (w170831 L'' (𝓞 L'') (m.w876779 L'' E''))) →
      v133500 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (w170831 L'' (𝓞 L'') (m'.w876779 L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := w654503.w181075 (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : w765773 ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := w654503.w284717 hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← w365541 L'' E'' rfl] at this
    exact this
  have w795580 : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      w249072 m' s H ↔ w249072 m s H := by
    intro L'' _ _ s H
    have w075085 : (∑ t : L →+* ℂ, Real.log (m'.w484065 t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.w484065 t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact w654503.w946352 fun t => Real.log (m.w484065 t).toReal / 2
    unfold w249072
    rw [w075085]
  exact ⟨⟨fun h => w127870 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => w974735 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => w127870 (fun _ _ _ s => w249072 m' s H) (fun _ _ _ s => w249072 m s H)
      (fun L'' _ _ s h => (w795580 L'' s H).1 h) h⟩

end w439130.w611278.w681870
