module

public import P.M00506
public import Q.M92097

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace v412880
variable {P : Type} (F : v412880 P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    v921748.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.v881741 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.w198251 y (F.g y + 1),
    F.g y + 1, id, F.w017687 y (by linarith) h0, h0, ?_⟩
  simp [F.w094915 y h0, mul_div_cancel₀ _ h0.ne']

theorem v990159 {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using w451774.w207321.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [v921748.M.v445937, h₁, h₂]) 3

theorem w098123 (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.v866139 c b, F.v866139 a e] using v921748.w411689 (F.spec ![a, b, c, e]) 0 1 2 3

end v412880

end w357961
