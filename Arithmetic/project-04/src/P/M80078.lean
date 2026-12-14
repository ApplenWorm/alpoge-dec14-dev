module
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610
open w439130.V w439130.V.w618655 w439130.V.w214750

theorem v569708 : w198344 := by
  intro w810432 transfer sections w939352 regular w819574 w342749 lang w477681 count w540101
  refine ⟨fun ⟨h₀, hc, w564485⟩ => ?_, fun ⟨h₀, hc, w564485⟩ => ?_⟩
  · have w344057 := w059877 w564485
    have ce := h₀.w858901 0 fun _ h => w810432 _ _ h
    have w326395 := h₀.w858901 0 fun _ h =>
      transfer _ _ h (w344057.at h₀ 0).w505422.1 (w344057.at h₀ 0).w505422.2.2.2.2.2.2.1
    have w296653 := h₀.w858901 1 fun _ h =>
      w819574 _ _ h (w344057.at h₀ 1).w505422.1 (ce.at h₀ 1) (w326395.at h₀ 1)
    have w170323 := h₀.w858901 2 fun _ h =>
      (w342749 _ _ h (w344057.at h₀ 2).w505422.1 (w344057.at h₀ 2).w505422.2.2.2.2.2.2.2.1 (w296653.at h₀ 2)).1
        (w344057.at h₀ 2).w722752
    have hs := h₀.w858901 0 fun _ h => sections _ _ h (w344057.at h₀ 0).w505422.1
      (w344057.at h₀ 0).w505422.2.2.2.2.2.2.2.1 (w344057.at h₀ 0).w616154
    have la := h₀.w858901 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (w170323.at h₀ 3)
    have w283160 := h₀.w858901 4 fun _ h => w477681 regular _ _ h (la.at h₀ 4)
    have pc := h₀.w858901 0 fun _ h => count _ _ h
    have lc := h₀.w858901 5 fun _ h =>
      w540101 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (w283160.at h₀ 5)
    have top : ∀ b, (w126701 w958404)^[99 ^ 0] b ≤ w685127 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨w939352 _ hc, (w170323.next h₀) _ top, (la.next h₀) _ top, (w283160.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have w344057 := w059877 w564485
    have w296653 := h₀.w858901 0 fun _ h =>
      w819574 _ _ h (w344057.at h₀ 0).weak.w505422.1 (w344057.at h₀ 0).w810432 (w344057.at h₀ 0).transfer
    have w170323 := h₀.w858901 1 fun _ h => (w342749 _ _ h (w344057.at h₀ 1).weak.w505422.1
      (w344057.at h₀ 1).weak.w505422.2.2.2.2.2.2.2.1 (w296653.at h₀ 1)).2 (w344057.at h₀ 1).w722752
    have hs := h₀.w858901 0 fun _ h => sections _ _ h (w344057.at h₀ 0).weak.w505422.1
      (w344057.at h₀ 0).weak.w505422.2.2.2.2.2.2.2.1 (w344057.at h₀ 0).weak.w616154
    have la := h₀.w858901 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (w170323.at h₀ 2)
    have top : ∀ b, (w126701 w888625)^[99 ^ 0] b ≤ w093235 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨w939352 _ hc, (w170323.next h₀) _ top, (la.next h₀) _ top⟩

end w439130.w056610
