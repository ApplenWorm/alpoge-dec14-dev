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
  choose π hS w592256 using fun (N : ℝ) (hN : N ≤ p) => w247468 (dep := dep) (K := K) hc hN
  have hb : ∀ N hN τ (P : ℝ → Prop),
      (restrictSupport K {a : v174850 dep | P (w935783 p τ a)}).map (π N hN) =
        w181772 p dep K N (restrictSupport K {a : v174850 dep | ¬ P (v957260 p τ a)}) := fun N hN τ P => by
    simpa only [w823769, w275957] using hS N hN fun w => P (w765952 p dep τ w)
  have w112245 : ∀ N hN τ γ, (w807993 p dep K τ γ).map (π N hN) = w181772 p dep K N (w240864 p dep K τ γ) :=
    fun N hN τ γ => by simpa only [w807993, w240864, not_le] using hb N hN τ (γ ≤ ·)
  have htop : ∀ N hN, (w679824 p dep K 1 N).map (π N hN) = ⊤ := fun N hN => by
    rw [← w792715]; simpa only [w679824, w360719, not_lt] using hb N hN 1 (· < N)
  refine ⟨fun N => if hN : N ≤ p then π N hN else 0, fun N hN => ?_, fun N hN => ?_,
    w437572 hc.zero, fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;>
    simp only [dif_pos hN]
  · exact LinearMap.range_eq_top.1 (top_unique ((htop N hN).symm.trans_le LinearMap.map_le_range))
  · exact w025986 _ (htop N hN) ((w112245 N hN 1 N).trans w406246)
  · exact w592256 N hN z _ _ (by simpa only [w582451, w518310, not_le] using hb N hN _ (· ≤ θ))
  · exact w112245 N hN τ γ

end w357961.w560388.w846893
