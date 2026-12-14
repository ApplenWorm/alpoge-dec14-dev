module

public import P.M29208
public import P.M35620
public import P.M91662
public import P.M15751

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology NumberField


theorem w191062 (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (w509079 K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, w648103 K P.1 w,
    w137933 K, fun w hw ↦ ?_⟩
  rw [← w346645 K hw, ← w620007 K hw,
    ← (w272059 K hw).tsum_add (w723059 K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [w648103, w889173]
  ring

end w883580
