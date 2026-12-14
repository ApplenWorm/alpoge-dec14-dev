import P.M64578

noncomputable section
namespace w439130.w906888.w731238
open w357961 w357961.w560388 w439130.w906888

namespace w885417

def v027228 {α : Type} : w689164 α → List α
  | .atom a => [a]
  | .sup x y => v027228 x ++ v027228 y
  | .inf x y => v027228 x ++ v027228 y

theorem w072095 {α : Type} (x : w689164 α) : x.v783589 (· ∈ v027228 x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end w885417

open w885417 in
theorem w780176 (h₁ : w730476) (h₂ : w227882) : w885417 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc w512847 hw
  obtain ⟨E, hE, w305471⟩ := hc.transport (τ := fun _ : Fin (v027228 x).length => G.w536022 dep) Z (Matrix.of w)
    (fun i => w607381 dep ((v027228 x).get i).y)
    (fun i => G.wt dep ((v027228 x).get i).s ((v027228 x).get i).t) w512847 hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (w607381 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.v099498 dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := w305471 ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (w072095 x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((v027228 x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end w439130.w906888.w731238
