module
public import P.M19263
public import P.M21385

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

theorem w316104 : w027323 := by
  intro hD w833363
  refine w965579 _ ?_ w833363
  intro k _ _ r ι ρ hρ ω G hS w144644 hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ w692779
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, w917678⟩ := w624160 k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS w144644 hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := w692779 q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, w917678 γ hγ x o hx hxo, hxq, hx'⟩

end w387988.w430892
