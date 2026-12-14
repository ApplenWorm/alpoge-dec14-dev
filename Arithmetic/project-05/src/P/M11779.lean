module
public import P.M70480
public import P.M18346
public import P.M37856
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w367575
open MvPolynomial w439130.V.w618655

private theorem w446235 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : w854558 g y a) : w854558 g (y ∘ e) a := by
  obtain ⟨H, w152520, w954584, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => w152520 ?_, w954584.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end w367575

open MvPolynomial w439130.V.w618655 w367575 in
theorem w122073 : w367575 := by
  intro w647901 G G' hG hT w932139 g k _ _ θ r ι _ ρ hρ ω w265480 hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := w647901 k r ι ρ hρ ω w265480 hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := w323274 Φ₀
  obtain ⟨m, T, hgm, w763151, w789912, w240261⟩ := v458856 hG w932139 hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (w496146 hG hi m).trans w763151
  have w839725 : g ≤ G' g := hgm.trans ((w424165 hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have w559697 : w970900 (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have w840286 := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := w310582 hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, v992012.mono w839725 (v992012.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold w607049.w809924
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [w559697]
    exact w789912.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (w611074.rename _).mono w839725, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact w741145
  · rw [w559697]
    exact w446235 e ((w240261 l).mono (by simpa using hmono 0 (by omega)))
  · rw [w559697]
    exact w446235 e ((w904254 hG hT.1 hD Φ ha w789912 hgm w240261 i l).mono (hmono 10 (by omega)))

end w387988.w430892
