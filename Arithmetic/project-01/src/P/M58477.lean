import P.M89221
import P.M05915
set_option autoImplicit false

namespace w341306
theorem w678882.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : w581013 T y) (ρ : Ω ≃ₐ[K] Ω) : w581013 T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (w678882.w391106 O i ρ))
  simpa using this

theorem w506500 : w557376 → v212767 := by
  intro w281353 K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), w581013 T y := fun y m O t σ i => w678882.v817048 (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := w678882.w022064 s q
    exact w678882.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, w678882.v460242 s, w678882.w670872 s, w678882.v857391 s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := w678882.v510590 M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := w281353 K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end w341306
