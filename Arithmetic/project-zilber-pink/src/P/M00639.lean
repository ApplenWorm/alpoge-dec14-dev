import P.M64578

noncomputable section
namespace w439130.w906888.w731238
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.E.w497490 w439130.w906888

private theorem w846585 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : w689164 α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [w689164.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [w689164.eval, ih, ih', hinf]

theorem w986556 (h : w730476) : w084748 := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE w745764
  obtain ⟨g, hg⟩ := w080701.w352282.w855205 hE w745764
  have w543903 : (fun α => w205776 g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.v995607 dep (ι → v608917 p), w130487 ξ E' (w515384 dep) σ a =
      (W.act.hom g).app Unit (w130487 ξ E (w515384 dep) σ a) := by
    intro a
    have frame : w012146 (Matrix.of (G.v099498 dep a.y (w515384 dep))) := (h p dep a.y (w515384 dep)).1
    simp only [w130487]
    rw [← w543903, ← hc.w515110.w163620 E _ _ g hE frame]
    rfl
  have word : x.eval (w130487 ξ E' (w515384 dep) σ) =
      (W.act.hom g).app Unit (x.eval (w130487 ξ E (w515384 dep) σ)) := by
    rw [← w846585 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.w610832 g Unit _).symm

end w439130.w906888.w731238
