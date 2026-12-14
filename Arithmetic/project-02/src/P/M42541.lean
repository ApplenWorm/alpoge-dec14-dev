import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

theorem w178445 : w802451 := by
  intro k w287946 L Ω F _ _ _ _ _ _ t hB C N ν W w493687 w890316 hG
  have hM := k.w453110 hB
  obtain ⟨b₀⟩ := k.w551985 hB
  obtain ⟨r, e, w477261, w041700⟩ := w493687 b₀
  have hli : LinearIndependent Ω e := w041700.v548843
  have w706962 : ∀ i, e i ∈ W := fun i => w477261 ▸ Submodule.subset_span ⟨i, rfl⟩
  choose w102596 w291209 using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (w102596 i).1 := fun i => (w102596 i).2
  let N' : v752461 L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (w102596 i).1, inferInstance⟩
  refine ⟨w493687, N', r, e, w477261, ?_, ?_⟩
  · intro γ b b' w495259 a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have w045192 : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have w525732 : b.w492574 γ' b' := fun c => by rw [hγ']; exact w495259 c
    have w194284 : ∀ i, C.ρ γ' (e i) = e i := fun i => w291209 i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (w102596 j).1) i).trans le_sup_right : (w102596 i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.w144029, w194284, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w706962 i)
    have h := w890316 γ' b b' w045192 w525732 _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (w287946 L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, w446629⟩, hw'⟩ := hab b hb
    intro a'
    rw [w446629 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (w706962 i))]
    exact hw' w hw a'

end w439130.w893729.v084879
