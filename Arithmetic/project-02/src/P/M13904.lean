import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w301061

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def v929462 {p : ℕ} (τ : Fin p → K) : IntermediateField L K :=
  (algebraicClosure (IntermediateField.adjoin L (Set.range τ)) K).restrictScalars L

theorem w901536 {p : ℕ} (τ : Fin p → K) (x : K) :
    x ∈ v929462 (L := L) τ ↔ IsAlgebraic (IntermediateField.adjoin L (Set.range τ)) x := by
  rw [v929462, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem v417229 {p : ℕ} (τ : Fin p → K) (x : K) (hx : IsAlgebraic (v929462 (L := L) τ) x) :
    x ∈ v929462 (L := L) τ := by
  set F' := IntermediateField.adjoin L (Set.range τ)
  have h1 : IsAlgebraic (algebraicClosure F' K) x := hx
  have h2 : x ∈ algebraicClosure (algebraicClosure F' K) K := mem_algebraicClosure_iff.2 h1
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h2
  obtain ⟨a, rfl⟩ := h2
  exact a.2

theorem w354012 {p : ℕ} (τ : Fin p → K) (a : Fin p) : τ a ∈ v929462 (L := L) τ :=
  (w901536 τ _).2 (isAlgebraic_algebraMap (R := IntermediateField.adjoin L (Set.range τ))
    (⟨τ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range τ)))

theorem v837297 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent L τ) :
    IsTranscendenceBasis L (fun a => (⟨τ a, w354012 τ a⟩ : v929462 (L := L) τ)) := by
  set E := v929462 (L := L) τ
  set τ₀ : Fin p → E := fun a => ⟨τ a, w354012 τ a⟩
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨AlgebraicIndependent.of_comp E.val hτ, ⟨fun e => ?_⟩⟩
  set Rx := Algebra.adjoin L (Set.range τ₀)
  have w428092 : Rx.map E.val = Algebra.adjoin L (Set.range τ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let φ : Rx ≃+* Algebra.adjoin L (Set.range τ) :=
    (Rx.equivMapOfInjective E.val Subtype.val_injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ w428092).toRingEquiv
  have he : IsAlgebraic (Algebra.adjoin L (Set.range τ)) (E.val e) :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 ((w901536 τ _).1 e.2)
  exact (isAlgebraic_ringHom_iff_of_comp_eq φ E.val.toRingHom Subtype.val_injective
    (by ext r; rfl)).1 he

end w301061

theorem w301061 : w206660 := by
  intro w544230 hSub L K _ _ _ _ X Δ p m τ f w423081
  obtain ⟨hτ, hf, -⟩ := w544230 L K X Δ p m τ f w423081
  exact ⟨w301061.v929462 τ, fun a => ⟨τ a, w301061.w354012 τ a⟩,
    fun i => ⟨f i, (w301061.w901536 τ _).2 (hf i)⟩, hSub L K _ ⟨X⟩,
    w301061.v417229 τ, w301061.v837297 τ hτ, fun _ => rfl,
    fun _ => rfl⟩

end w439130.w633140
