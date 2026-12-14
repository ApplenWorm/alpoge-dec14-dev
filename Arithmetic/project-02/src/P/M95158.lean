import P.M64578

open Filter Topology
noncomputable section
namespace w439130.w906888.w731238
open w357961 w357961.w560388

namespace w227882

variable {α L : Type} [w694147 L]

theorem v588600 (Θ : LatticeHom L L) (s : α → L) (x : w689164 α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [w689164.eval]
  | sup x y hx hy => simp [w689164.eval, hx, hy]
  | inf x y hx hy => simp [w689164.eval, hx, hy]

theorem w801938 {s t : α → L} (x : w689164 α) (h : x.v783589 fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [w689164.eval, w689164.v783589] using h
  | sup x y hx hy =>
    simp only [w689164.v783589] at h
    simpa [w689164.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [w689164.v783589] at h
    simpa [w689164.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem w287544 {p q : α → Prop} (x : w689164 α) (h : x.v783589 p) (hpq : ∀ a, p a → q a) : x.v783589 q := by
  induction x with
  | atom a => simpa [w689164.v783589] using hpq a (by simpa [w689164.v783589] using h)
  | sup x y hx hy =>
    simp only [w689164.v783589] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [w689164.v783589] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end w227882

open w227882 in
theorem w854375 (h : w229659) : w227882 := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → w560912 L), (∀ ε > 0, w919496.val (x.eval fun a => (g a).step (b a)) ≤
      w919496.val (x.eval fun a => (f a).step (b a - ε))) →
      w919496.val (x.eval fun a => (g a).step (b a)) ≤ w919496.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, w107972, w264725⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      w801938 x (w287544 x w264725 fun a ha => (ha (b a)).1)
    rw [← w107972, v588600]
    exact w919496.strict.monotone hle
  · obtain ⟨Θ, w107972, w264725⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [v588600]
      exact w801938 x (w287544 x w264725 fun a ha => (ha (b a)).2)
    exact (w919496.strict.monotone hle).trans_eq (w107972 _)

end w439130.w906888.w731238
