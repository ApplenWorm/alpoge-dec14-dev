module
public import P.M77087
public import P.M23836
public import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112 w903466

theorem w239044.w205776 {m : ℕ} [NeZero m] {τ : ℝ} {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w239044 τ E V) (hV : Loc V)
    (g : w328301) : w239044 τ (w205776 g E) (w205776 g V) := by
  refine ⟨h.1.w205776 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w398963 m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, w513829⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := w513829 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [w398963, h1, h2]
  have e : (fun ω => w357961.w080701.w205776 g E ω ≠ w398963 m (w357961.w080701.w205776 g V) ω) =
      w357961.w080701.w205776 g (fun ω => E ω ≠ w398963 m V ω) := rfl
  rw [e, w428642 g hA]
  exact h.2

theorem w178017.w504450 (w : w178017) (P : Nat.Primes) (g : w328301) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : w485894 (P : ℕ) (v036057 P γ)) {e : w131897 → ZMod (P : ℕ)} (he : w369767 e) :
    dist (w.A.w420401 P (g • y)) (w.w173384 P γ e) = dist (w.A.w420401 P y) (w.w173384 P γ (w205776 g⁻¹ e)) := by
  have hb : g⁻¹ • w.w173384 P γ e = w.w173384 P γ (w205776 g⁻¹ e) := by
    unfold w178017.w173384
    rw [← Core.w436187, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [w484024, ← smul_inv_smul g (w.w173384 P γ e), hb, _root_.dist_smul]

end w883580
