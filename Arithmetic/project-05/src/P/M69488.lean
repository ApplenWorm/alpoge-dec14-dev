module
public import P.M57073

@[expose] public section

noncomputable section
namespace w387988.w430892
open w439130.V.w618655

namespace w932462

theorem w398850 {k Ω ι : Type} [Field k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (w : ι → Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ gen w) (x : Ω) (hx : IsAlgebraic (gen w) x)
    (hfix : ∀ σ : Ω ≃ₐ[k] Ω, (∀ i, σ (w i) = w i) → σ x = x) : x ∈ gen w := by
  set F := gen w
  let L := algebraicClosure F Ω
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  haveI : IsGalois F L := {}
  by_contra hxF
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  obtain ⟨τ, hτ⟩ : ∃ τ : L ≃ₐ[F] L, τ ⟨x, hxL⟩ ≠ ⟨x, hxL⟩ := by
    by_contra h
    push_neg at h
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (k := F) (⟨x, hxL⟩ : L)).mpr h)
    have hyx : (y : Ω) = x := congrArg Subtype.val hy
    exact hxF (hyx ▸ y.2)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L Ω
  let A := Algebra.adjoin L (Set.range ((↑) : s → Ω))
  haveI : IsAlgClosure A Ω := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e : A ≃+* A := hs.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s τ.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  have he : ∀ l : L, e (algebraMap L A l) = algebraMap L A (τ l) := by
    intro l
    simp [e, MvPolynomial.algebraMap_eq]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  let σ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e
  have hσ : ∀ l : L, σ (l : Ω) = (τ l : Ω) := by
    intro l
    have h1 := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap L A l)
    rw [he] at h1
    simpa using h1
  have w001928 : ∀ y : F, σ (y : Ω) = y := by
    intro y
    have hyL : (y : Ω) ∈ L := L.algebraMap_mem y
    have h2 : (⟨(y : Ω), hyL⟩ : L) = algebraMap F L y := rfl
    have h3 := hσ ⟨y, hyL⟩
    rw [h2, τ.commutes] at h3
    exact h3
  let w673535 : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := σ) fun c => w001928 ⟨_, hk c⟩
  have w440177 : ∀ i, w673535 (w i) = w i := fun i =>
    w001928 ⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  apply hτ
  apply Subtype.ext
  rw [← hσ]
  exact hfix w673535 w440177

end w932462

end w387988.w430892
