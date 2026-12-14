import P.M90680
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185
open w413276 in
theorem w623547 : v285448 → w353424 := fun _ n r X Y π hp => by
  have w528749 : ∀ y, w516496 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.w528749
  refine ⟨fun c => ⟨⟨_, w976568 π c⟩, fun c' h hc => ⟨w499379 w528749 h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => w683382 fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(w742965 w528749 h hc hy).1, (w742965 w528749 h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : w516496 π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.v509008.2 fun i => (hl i).2.1
    refine ⟨w499379 w528749 h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : w225892 (fun y => w683382 fun i => ν (π y i)) c' (c' x) = w683382 fun i => w225892 ν (c i) (c i (π x i)) := by
      unfold w225892
      rw [(w742965 w528749 h hc hx).1, (w742965 w528749 h hc hx).2, c'.left_inv hx, w684289, w684289]
      exact congrArg w683382 (funext fun i => by rw [(c i).left_inv (h.v509008.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨w471955 fun i => (q i).1, ?_⟩
    have f := (w909266 (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg v034485 f).symm
    rw [w556394, w556394, funext fun i => (q i).2]
  · rw [hp.g, hp.g, w556394, w001122, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [w002699]; exact ha _ _
end w675311.w776185
