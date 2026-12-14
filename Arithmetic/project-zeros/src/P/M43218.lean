module

public import P.M39422

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w484911 {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (w501155 : ι → G) (num start : ι → ℕ) :
    w577524 η φ (fun k => w501155 (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      w577524 η φ w501155 num start := by
  classical
  funext τ u
  unfold w577524
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if w501155 i = τ then
    w697876 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end w920300.w124839
