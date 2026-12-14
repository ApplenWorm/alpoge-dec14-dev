import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def w764687 (u c : ι → ZMod N) : (w536022 dep → ZMod N) →+ (w536022 dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.w036615.v153197 β) * v (β, true)
    | (β, true) => u (G.w036615.v153197 β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem w183534 (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (w764687 (dep := dep) u c) := by
  intro w
  let x : w036615 dep → ZMod N := fun β => ((hu (G.w036615.v153197 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.w036615.v153197 β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.w036615.v153197 β) * x β + c (G.w036615.v153197 β) * x β = w (β, false)
    ring
  · show u (G.w036615.v153197 β) * (((hu (G.w036615.v153197 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.w036615.v153197 β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem w956306 (q : ℕ) (w892880 : ι → ℕ) (z : ι → ℤ) (E : w536022 dep → w131897 → ZMod N) (ω : w131897) :
    (fun α => w565990 q w892880 z E α ω) =
      w764687 (fun l => (q : ZMod N) ^ w892880 l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem w790557 : w805781 := by
  intro _ ι _ _ dep N q _ w892880 z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := w183534 (dep := dep) (fun l => (q : ZMod N) ^ w892880 l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (w080701.w904530 _ hs)
    convert this using 1
    funext ω
    exact w956306 q w892880 z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.w036615.v153197 β) : ZMod N) * E (β, true) ω +
          y (G.w036615.v153197 β) * ((q : ZMod N) ^ w892880 (G.w036615.v153197 β) * E (β, true) ω) =
        E (β, false) ω + (z (G.w036615.v153197 β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end w439130.E.w816080
