import P.M11232
import P.M19154

set_option autoImplicit false
noncomputable section
open IntermediateField Set w803620 MvPolynomial
open w848704 (w687479)

namespace w675311.K

theorem w518658.v105279 {F k E : Type} [Field F] [Field k] [Field E] [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E]
    (fg : v021549 F k) {n : ℕ} {O : ValuationSubring E} {u : Fin n → E} {i : Fin n} (h : w220459 k O u i) :
    ∃ (n' : ℕ) (u' : Fin n' → E) (i' : Fin n'), w220459 F O u' i' := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  have tb := w398686 hs h.1
  let e := (Fintype.equivFin (s ⊕ Fin n)).symm
  refine ⟨_, _, e.symm (.inr i), tb.comp_equiv e, by simpa using h.2.1, fun P p0 v => ?_⟩
  let f : Fin (Fintype.card (s ⊕ Fin n)) → MvPolynomial (Fin n) k := fun j => (e j).elim (fun a => C a.1) X
  have ev : aeval (Sum.elim (algebraMap k E ∘ Subtype.val) u ∘ e) P = aeval u (bind₁ f (map (algebraMap F k) P)) := by
    rw [aeval_bind₁, aeval_map_algebraMap]
    refine congrArg (fun g => aeval g P) (_root_.funext fun j => ?_)
    simp only [f, Function.comp_apply]
    rcases e j with a | a <;> simp
  rw [ev]
  refine h.2.2 _ (fun z => p0 (algebraicIndependent_iff.1 (tb.comp_equiv e).1 P (by rw [ev, z, map_zero]))) fun m => v ?_
  obtain ⟨j, a, b⟩ := mem_vars_bind₁ _ _ m
  have : e j = .inr i := by
    simp only [f] at b
    revert b
    rcases e j with a | a <;> simp [eq_comm]
  rw [← this, Equiv.symm_apply_apply]
  exact vars_map _ _ a

theorem w518658.v042171 {F k : Type} [Field F] [Field k] [Algebra F k] (fg : v021549 F k) :
    ∃ (d : ℕ) (t : Fin d → k), IsTranscendenceBasis F t := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := fg_top_iff.1 fg
  have := finite_of_algebraicIndependent hs.1
  have := Fintype.ofFinite s
  exact ⟨_, _, hs.comp_equiv (Fintype.equivFin s).symm⟩

theorem w036475 : w914356 → w701582 → v939668 → w680117 → w090445 → v028199 → v745445 → v476997 → w126824 → v810778 →
    w545069 → w277772 := by
  intro o w613781 w603763 w590779 w022695 co cs re w601501 w845117 w130284 k E _ _ _ _ n
  induction n using Nat.strong_induction_on generalizing k with | _ n ih => ?_
  intro q z D y μ w357546 w557745 _ l m x π fg al w837908 tm
  refine (w613781 k E n q z D y μ w357546 w557745 l x al).elim id fun ⟨X, bu, h1, d0⟩ => False.elim ?_
  obtain ⟨r, η, c, ε, w575353, w057762, w384715⟩ := w590779 k E n z D μ X w357546 bu d0 (w603763 k E n z D μ X w357546 bu l m x π w837908 tm (h1 ▸ one_pos))
  obtain ⟨Ω, w, D', kl, w442252, ge, w665339⟩ := cs k E n r z D η w357546 w384715.ind w384715.closed
    (co k E n r z D η w357546 w384715.ind w384715.closed (w022695 k E n z D μ X w357546 bu r n η c ε z w384715))
  obtain ⟨m', π', p0, tm'⟩ := re k Ω E n r m z D w D' μ _ π w357546 w665339 w837908 tm
  have := w684624 k Ω
  let _ : Algebra w687479 E := ((algebraMap k E).comp (algebraMap w687479 k)).toAlgebra
  have : IsScalarTower w687479 k E := .of_algebraMap_eq' rfl
  let _ : Algebra w687479 Ω := ((algebraMap k Ω).comp (algebraMap w687479 k)).toAlgebra
  have : IsScalarTower w687479 k Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower w687479 Ω E := .of_algebraMap_eq' rfl
  have le : ∀ S : Set E, adjoin k S ≤ (adjoin Ω S).restrictScalars k := fun S => adjoin_le_iff.2 (subset_adjoin Ω S)
  have w289646 : w133201 Ω y μ := ⟨top_unique fun a _ => le _ (w557745.1.ge trivial), w557745.2⟩
  have w741901 : Algebra.IsAlgebraic (adjoin Ω (range x)) E := ⟨fun a =>
    (al.isAlgebraic a).ringHom_of_comp_eq (IntermediateField.inclusion (le _)).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective (le _)) rfl⟩
  have w733864 := v021549.trans fg w442252
  obtain ⟨s, t, hs⟩ := w518658.v042171 w733864
  obtain ⟨M, M0, l', b, γ, hγ, H⟩ := w845117 Ω E _ r q _ w D' y μ w733864 hs w665339 ge w289646
    (w601501 Ω E r q w D' y μ w665339 w289646 l x w741901 (ih r w057762 Ω q w D' y μ w665339 w289646 l m' x π' w733864 w741901 p0 tm'))
  refine w130284 k E n z D μ X w357546 bu r η c ε Ω w D' w575353 w384715 kl w665339 ⟨M, M0, l', b, γ, hγ, fun s => (H s).imp fun G g =>
    ⟨g.1, g.2.1, fun O n u i hd => ?_⟩⟩
  obtain ⟨n', u', i', h⟩ := w518658.v105279 fg hd
  exact g.2.2 O n' u' i' h

end w675311.K
