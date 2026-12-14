module

public import P.M87689
public import P.M95262
import P.M49778

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w080086

def w983067 : Fin 4 → w651222 := ![(0, false), (1, false), (0, true), (1, true)]

def w575383 (i : Fin 4) (b : Bool) : w651222 := w983067 (v810778.v992182 i b)

open w631022 in
private theorem w441712 {g : ℕ} (s : w379801 g) (i : Fin 4) :
    v155653 (w694462 (w544040 s (w575383 i false))) (w694462 (w544040 s (w575383 i true))) ∨
      v155653 (w694462 (w544040 s (w575383 i true))) (w694462 (w544040 s (w575383 i false))) := by
  fin_cases i <;> simp [w575383, w983067, v810778.v992182, w544040, w694462, v155653] <;> omega

theorem w354128 (κ : ℕ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → v297605)
    (hm : v879065 κ → Λ), Function.Injective pos ∧
    (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : w379801 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) →
      ∃ π : w552288 (κ * h) → Λ,
      ∑ s, ∑ i, load s i *
          dist (pos (π (w544040 s (w575383 i false)))) (pos (π (w544040 s (w575383 i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (v614483 e))) (pos (hm (w387122 e))) ≤ 3 := by
  open w631022 in
  refine ⟨v205952 κ, inferInstance, inferInstance, (v485645 ·), fun e => ⟨v929462 e, w936693 e⟩,
    w947601.comp Subtype.val_injective, w697668,
    fun p q => by linarith [w707366 p.2 q.2], fun h hh load hl => ?_⟩
  obtain ⟨s, hs, hsum⟩ := w083346 hh (W := _ × _)
    (fun w => w694462 (w544040 w.1 (w575383 w.2 false))) (fun w => w694462 (w544040 w.1 (w575383 w.2 true)))
    (fun w => w441712 w.1 w.2) (Function.uncurry load) (fun w => hl w.1 w.2)
  refine ⟨fun e => ⟨box h s (w694462 e), w868438 hs e⟩, ?_,
    fun e => by linarith [w677731 hs e]⟩
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hsum

end w080086

end w357961
