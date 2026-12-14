module
public import P.M52545
public import P.M05796
public import P.M51880
public import P.M19620
import P.M62551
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
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k}

namespace w763190

theorem w150268 {Γ' : Type} (Z : w131897 → Γ') : w848504 {x : h.W.M.F | v050344 Z x ∧ w521195 x} := by
  refine ⟨⟨v887503.w918122 Z, ?_⟩, fun c x hx => ⟨w181844.w979112 hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨w181844.w005887 hx.1 hy.1, h.toExt.w038301.2.1 x y hx.2 hy.2⟩⟩
  exact (w999140 (0 : h.W.M.F)).2 (by simpa using (h.toExt.w021369 0 0 0 1).2.2.1)

theorem w295112 (hX : w380137 w975236) {x x' : κ → h.W.M.F} (hx : ∀ k, v050344 (w975236 k) (x k) ∧ w521195 (x k))
    (hx' : ∀ k, v050344 (w975236 k) (x' k) ∧ w521195 (x' k)) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.w175832
  obtain ⟨-, hd, -, hb⟩ := w890687 (W := h.W) (Z' := fun _ : w131897 => ()) hX
    (v724198.w873154 (Loc.v361912 hX.1)) (fun k => w150268 h (w975236 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (v887503.w918122 _) (v887503.w918122 _)
  exact ⟨by simpa using hd, hb⟩

end w763190

open w763190

theorem w532806 (hX : w380137 w975236) (a b : κ → h.W.M.F) (ha : ∀ k, v050344 (w975236 k) (a k) ∧ w521195 (a k))
    (hb : ∀ k, v050344 (w975236 k) (b k) ∧ w521195 (b k)) :
    w381257 Finset.univ a ⊞₂ w381257 Finset.univ b = w381257 Finset.univ fun k => a k ⊞₂ b k := by
  exact (w295112 h hX ha hb).2

theorem w780726 (hX : w380137 w975236) (x x' : κ → h.W.M.F) (hx : ∀ k, v050344 (w975236 k) (x k) ∧ w521195 (x k))
    (hx' : ∀ k, v050344 (w975236 k) (x' k) ∧ w521195 (x' k)) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (w295112 h hX hx hx').1

theorem w950493 {Δ : κ → Type} {V : ∀ k, w131897 → Δ k} (hV : w380137 V) (hL : ∀ k, Loc (V k)) :
    w381257 Finset.univ (fun k => w851296 h.W (V k)) = w851296 h.W (fun ω k => V k ω) := by
  rw [← w231015 h.W hV hL]
  simp [w392675]

end w883580.Field.v690086
