import P.M93984
import P.M13409

set_option autoImplicit false
noncomputable section

namespace w675311.B
theorem w462059 : w639336 → w174305 := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases w736679.split o.w410916 fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have w745764 := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := w736679.w648733 E w745764 o.w102785 fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, w269440, w374330⟩ := w736679.w767405 o.w102785 o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have w731930 : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have w087680 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => w731930 _]
    exact w745764
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, w915672, w905775, w383179⟩ := w736679.v761359 E hL o.w420516 f2 w269440 (by rwa [Function.update_self]) (fun j => (w745764 _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact w087680 i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, w731930]
      exact w087680 j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, w731930]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (w736679.v777704 hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, w736679.w750059 ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, w915672, w905775, fun s m => ?_, fun D h a => w374330 (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := w383179 (algebraMap K L s) (by rwa [w731930])
    rw [w731930] at this
    exact this
end w675311.B
