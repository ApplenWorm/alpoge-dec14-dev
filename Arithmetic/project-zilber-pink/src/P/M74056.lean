module
public import P.M52545
public import P.M05796
public import P.M51880
import P.M19620
import P.M62551
import P.M81169
import P.M89781
import P.M71103
import P.M65838
import P.M94857
import P.M09290
import P.M79006
import P.M01722
import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w816920 {Γ : Type} (Z : w131897 → Γ) : Set h.W.M.F := {x | v050344 Z x ∧ w521195 x}

theorem w471628 {Γ : Type} (Z : w131897 → Γ) : w848504 (w816920 h Z) := by
  refine ⟨⟨v887503.w918122 Z, w368836.w019281⟩, fun c x hx => ⟨w181844.w979112 hx.1 c,
    h.w038301.2.2 c x hx.2⟩, fun x hx y hy => ⟨w181844.w005887 hx.1 hy.1, h.w038301.2.1 x y hx.2 hy.2⟩⟩

theorem w734171 {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k} (hX : w380137 w975236)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ w816920 h (w975236 k)) (hx' : ∀ k, x' k ∈ w816920 h (w975236 k)) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.w175832
  obtain ⟨-, hd, -, hb⟩ := w890687 (W := h.W) (Z' := fun _ : w131897 => ()) hX
    (v724198.w873154 (Loc.v361912 hX.1)) (fun k => w471628 h (w975236 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (v887503.w918122 _) (v887503.w918122 _)
  refine ⟨?_, hb⟩
  simpa using hd

end w883580.Field.v690086
