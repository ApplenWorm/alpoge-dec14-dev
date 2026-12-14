module
public import P.M37235
public import P.M50432
public import P.M57073
public import P.M16151
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w334195
open w439130.V.w618655

theorem w394141 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) {S : w192698} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.w778601 (G g) θ P o ξ C) {x : C} (hx : w854558 (G (G g)) Γ.u x) :
    w854558 (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : v074912.v602443 G := hT.1
  let E : w198150 :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have w857782 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have w944431 : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have w633919 : G g + 1 ≤ G (G g) := hG.w877084 1 (G g)
  have w887369 : E.w889322 (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact w412709.w803655 (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have w578199 : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.w588566 _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ w887369 w578199

end w387988.w430892.w334195
