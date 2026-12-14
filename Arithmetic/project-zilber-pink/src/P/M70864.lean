module
public import P.M52545
public import P.M30227
import P.M48550

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (A : v746865) {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k}

theorem w861139 (hX : w380137 w975236) (a b f : κ → A.M.F)
    (ha : ∀ k, v050344 (w975236 k) (a k) ∧ (a k).v463997 = 0) (hb : ∀ k, v050344 (w975236 k) (b k) ∧ (b k).v463997 = 0)
    (hf : ∀ k, v050344 (w975236 k) (f k) ∧ (f k).v463997 = 0) (r : ℝ≥0) :
    (w381257 Finset.univ a ⊞₂ r • w381257 Finset.univ f) ⊞₂ (w381257 Finset.univ b ⊞₂ r • w381257 Finset.univ f) =
      w381257 Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ w816920 A (w975236 k) := fun k => (w471628 A (w975236 k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ w816920 A (w975236 k) :=
    fun k => (w471628 A (w975236 k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ w816920 A (w975236 k) :=
    fun k => (w471628 A (w975236 k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [w024786, (w734171 A hX (fun k => ha k) hrf).2, (w734171 A hX (fun k => hb k) hrf).2,
    (w734171 A hX haf hbf).2]

theorem w216970 (hX : w380137 w975236) (s f : κ → A.M.F) (hs : ∀ k, v050344 (w975236 k) (s k) ∧ (s k).v463997 = 0)
    (hf : ∀ k, v050344 (w975236 k) (f k) ∧ (f k).v463997 = 0) (r : ℝ≥0) :
    w381257 Finset.univ s ⊞₂ (2 * r) • w381257 Finset.univ f = w381257 Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ w816920 A (w975236 k) :=
    fun k => (w471628 A (w975236 k)).smul (2 * r) (f k) (hf k)
  rw [w024786, (w734171 A hX (fun k => hs k) h2f).2]

theorem w780726 (hX : w380137 w975236) (x x' : κ → A.M.F) (hx : ∀ k, v050344 (w975236 k) (x k) ∧ (x k).v463997 = 0)
    (hx' : ∀ k, v050344 (w975236 k) (x' k) ∧ (x' k).v463997 = 0) :
    dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (w734171 A hX (fun k => hx k) (fun k => hx' k)).1

theorem w950493 {Δ : κ → Type} {V : ∀ k, w131897 → Δ k} (hV : w380137 V) (hL : ∀ k, Loc (V k)) :
    w381257 Finset.univ (fun k => w851296 A.tow058570 (V k)) = w851296 A.tow058570 (fun ω k => V k ω) := by
  rw [← w231015 A.tow058570 hV hL]
  simp [w392675]

end w883580
