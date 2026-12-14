module

public import P.M86514

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure w771790 (D : w974874 B) (Z W : Type) : Type 1 where
  w084172 : Type
  w806956 : Type
  Dc : D.J → Type
  [w767953 : Fintype w084172]
  [w108108 : DecidableEq w084172]
  [w455477 : Nonempty w084172]
  [w728053 : Fintype w806956]
  [w133566 : DecidableEq w806956]
  [w986872 : Nonempty w806956]
  [w592617 : ∀ j, Fintype (Dc j)]
  [w410191 : ∀ j, Nonempty (Dc j)]
  u : B → w084172 → Z → W
  θ : B → w084172 → Z → ℚ
  η : ∀ j, w084172 → Dc j → w806956 → ℚ

attribute [instance] w771790.w767953 w771790.w108108 w771790.w455477 w771790.w728053 w771790.w133566 w771790.w986872 w771790.w592617
  w771790.w410191

namespace w771790
variable {D : w974874 B} (t : w771790 D Z W)

def v125779 (b : B) : ℝ := Real.log (Fintype.card t.w084172) * w772680 (D.v048733 b) +
  Real.log (Fintype.card t.w806956) * ∑ j with D.w860584 j = b, D.v725453 j

@[reducible] def w430632 : D.A ⊕ D.J ⊕ D.J → Type := w933840 (fun _ => t.w084172) (w933840 t.Dc fun _ => t.w806956)

def w088085 (T : w889322 B Z W V X) (x : ∀ p, w933840 X t.w430632 p) : ℚ :=
  ∑ l : B → t.w084172, if ∀ a, D.w263723 a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.w860584 j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.v038025 (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def w542240 (i : D.C) : ℝ := Real.log (Fintype.card t.w084172) * D.w476309 i +
  ∑ j with D.w522467 j = i, D.v725453 j * (Real.log (Fintype.card t.w806956) - Real.log (Fintype.card (t.Dc j)))

end w771790

def w974874.w357705 (D : w974874 B) (y : V → v297605) : V ⊕ D.A ⊕ D.J ⊕ D.J → v297605 :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.w392221 j)) D.w555256))

end w357961.v174784
