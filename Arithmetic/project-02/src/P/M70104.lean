import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w844262 : w631128 := by
  intro w344057 sp en w130284 w991681 K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (v059528 sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en w687479 K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (w344057.trop w687479 ⊤).neg _ ((w344057.trop w687479 ⊤).log _
    (w344057.mat w687479 (Fin M) ⊤ _ (fun τ => (w479701 Q f).map τ.φ) _ (fun i j => (w344057.alg w687479 ⊤).atom _ trivial)
      ((w130284 w687479 ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (w344057.totals Unit (pure ()) w687479 (fun _ => RingHom.id w687479) Empty Empty.elim
    (w722995.w125895 _ (B := fun _ => w687479) fun _ => RingHom.id w687479)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, v840495 (RingHom.id w687479) S - v840495 (RingHom.id w687479) T, hf, fun E _ _ _ T' w512847 => ?_⟩
  simp only [w991681 w687479 K X s b hb L 1 M Q g f one_pos hL hQ (v359387.v509008 hf)]
  exact h1 E T' w512847

end w439130.w893729.v999155
