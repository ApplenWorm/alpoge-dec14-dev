module
public import P.M70160
public import P.M70818
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w625872.w205776 {w : w178017 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : w131897 → ZMod ((P : ℕ) ^ n)} {V : w131897 → 𝓞 L} (h : w.w625872 P n τ E V) (hV : Loc V) (g : w328301) :
    w.w625872 P n τ (w205776 g E) (w205776 g V) := by
  refine ⟨h.1.w205776 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.w293067 P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, w513829⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := w513829 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => w357961.w080701.w205776 g E ω ≠ w.w293067 P n (w357961.w080701.w205776 g V ω)) =
      w357961.w080701.w205776 g (fun ω => E ω ≠ w.w293067 P n (V ω)) := rfl
  rw [e, w428642 g hA]
  exact h.2

private theorem w058710 (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740) (g : w328301) (y : w.W.M.F) :
    w.v040221 P (g • y) = g • w.v040221 P y := by
  simp only [w178017.v040221, dif_pos hP, v166225.w420401, w507421.w420401]
  refine w560912.w014939 (D := Set.univ) dense_univ fun a _ => ?_
  rw [w560912.w040377, w058570.v050755, w058570.w372066, w058570.v050755, w058570.w372066,
    w560912.w040377]
  simp only [w.w509221]
  exact w.w009409 P (w.w564355 P hP) (w.ι P hP) g (y.step a)

theorem w504450 (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740) (g : w328301) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : w485894 (P : ℕ) (v036057 P γ)) {e : w131897 → ZMod (P : ℕ)} (he : w369767 e) :
    dist (w.v040221 P (g • y)) (w.v886128.w173384 P γ e) = dist (w.v040221 P y) (w.v886128.w173384 P γ (w205776 g⁻¹ e)) := by
  have hb : g⁻¹ • w.v886128.w173384 P γ e = w.v886128.w173384 P γ (w205776 g⁻¹ e) := by
    unfold w883580.w178017.w173384
    rw [← Core.w436187, (w.v886128.digits P).eqv _ hγ g⁻¹ e he]
  rw [w058710 w P hP g y, ← smul_inv_smul g (w.v886128.w173384 P γ e), hb]
  exact _root_.dist_smul g _ _

end w178017

end w883580.Field.v690086
