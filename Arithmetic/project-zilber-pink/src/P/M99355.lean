module
public import P.M04735
public import P.M90789
public import P.M10057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086.w808030
open w357961 w357961.w080701 w903466

theorem w379021 (w : w883580.w178017) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) : w521195 (w.v439092 P n a E) := by
  unfold w178017.v439092
  split_ifs with h
  · have hN : w521195 (w255659 (w.sys P h) n a E) := (w883580.Cone.w005909 (w.sys P h) ha).w252960 E hE
    rw [w999140] at hN ⊢
    rw [← w883580.w286544, hN, Core.w272226]
  · intro q _
    simp

end w883580.Field.v690086.w808030
