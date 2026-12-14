module

public import P.M34014
public import P.M88912
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

theorem w200813 (data : w478375) (w348724 : w836408) (move : w507401) (base : w839685)
    (congr : w529491) (w163620 : w091798) (names : w056589) (pull : w762519) (w990904 : w512938)
    (w493637 : w102501) (w215328 : w270200) (w381272 : w380269) (second : w057482) (w635548 : w268939)
    (w441847 : w010852) : w257092 := by
  intro _ w876644 lines p _ _ W _ D S U lam m hU hI ok
  have w998745 : w474422 := move w876644
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨w575309 R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base w348724 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a w512847 w189426 hw
    exact pull w348724 w998745 names p W D S U lam m hU hI ok R Z L w a w512847 w189426 hw
  · intro A σ _ _ _ Z w a g w512847 hw
    exact w163620 w348724 w998745 p W D S U lam m hU hI ok R Z w a g w512847 hw
  · intro A σ _ _ _ Z w w' a w512847 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a w512847 hw hc
  · intro A _ _ Z l w512847
    have e0 : (1 : w234091 p m).1 (v663444 0) = v663444 0 := rfl
    have e1 : v481252 (1 : w234091 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, w205776 (v735729 m Z) (w357546 (Function.Embedding.refl ℕ) ((1 : w234091 p m).1 (v663444 (w585325 A k)))) = Z k :=
      w348724 p m Z w512847
    exact ⟨_, w990904 p W D S U lam m hU hI ok R Z _ 1 l w512847 e0 e1 spec,
      w493637 w348724 w998745 p W D S U lam m hU hI ok R Z _ 1 l w512847 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' w512847 hZ'
    exact w215328 w348724 w998745 w990904 w493637 w635548 w441847 p W D S U lam m hU hI ok R Z Z' w512847 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact w381272 p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second w348724 w998745 w990904 w493637 w635548 w441847 p W D S U lam m hU hI ok R ι i l c hc

end w920300.w296662.w565755
