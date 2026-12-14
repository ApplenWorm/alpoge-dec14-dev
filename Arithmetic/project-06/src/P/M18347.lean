import P.M96865
import P.M42386

noncomputable section
namespace w439130.v262029.v819083.w891367
open w439130.V.v817492 w439130.V.v817492.w382503
open Fintype (card)

theorem w330990 : w229032 := by
  intro w637352 F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ w741417 Ω hz w976298 w063443 w477261
  classical
  obtain ⟨β, hβ⟩ := w637352 F E γ (Algebra.adjoin F (y : Set E)) Ω w976298 w063443
  set c' : γ → E := algebraMap F E ∘ c
  let w589363 : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.w481404 c' t₀ w741417 (Sum.elim (w589363 p) 0) (.inl i)
  have w784412 : ∀ b, (fun i => 𝒮.w481404 c' t₀ w741417 (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • w589363 (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.w481404 c' t₀ w741417 (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, w686845]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨w057020, w845685⟩ := w698992 (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (w057020 b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [w528807] at w477261 ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (w477261 v)
    refine (Submodule.span_le.2 ?_).trans (w845685.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact w784412 b
    · congr 2
      funext b i
      dsimp only
      cases w057020 b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (w418204 𝒮 c' t₀ w741417 _).symm
      | some p => rfl

end w439130.v262029.v819083.w891367
