module
public import P.M17682
public import P.M19582
import P.M93783

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open w062986 in
theorem w955033 {c : ℕ → ℕ} (hc : w653020 p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, v411299 p dep K π (w888348 p dep c K) := by
  classical
  choose π₀ w428092 w592256 using fun (N : ℝ) (hN : N ≤ p) => w247468 (dep := dep) (K := K) hc hN
  have w112245 : ∀ N hN τ γ, (w807993 p dep K τ γ).map (π₀ N hN) = w181772 p dep K N (w240864 p dep K τ γ) := fun N hN τ γ => by
    simpa only [w807993, w240864, w823769, w275957, not_le] using w428092 N hN fun w => γ ≤ w765952 p dep τ w
  have hle : ∀ N hN τ γ, (w582451 p dep K τ γ).map (π₀ N hN) = w181772 p dep K N (w518310 p dep K τ γ) := fun N hN τ γ => by
    simpa only [w582451, w518310, w823769, w275957, not_le] using w428092 N hN fun w => w765952 p dep τ w ≤ γ
  have hlt : ∀ N hN, (w679824 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← w792715]
    simpa only [w679824, w360719, w823769, w275957, not_lt] using w428092 N hN fun w => w765952 p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, w437572 hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact w025986 _ (hlt N hN) ((w112245 N hN 1 N).trans w406246)
  · exact w592256 N hN z _ _ (hle N hN _ θ)
  · exact w112245 N hN τ γ

end w357961.w560388.w846893
