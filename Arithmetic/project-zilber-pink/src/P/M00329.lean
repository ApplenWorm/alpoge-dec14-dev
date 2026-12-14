module

public import P.M72789
public import P.M00506
import P.M83509

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : w724855} [Nonempty V]

theorem w451035.w482530 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, w451035 O (S i) (T i)) : w451035 O (∑ i, S i) (w264436 T) :=
  OrderDual.w624244 hT h

theorem v412880.v974137.le' {P : Type} {F : v412880 P} (hF : F.v974137 O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : w451035 O S T) (y : V → P) :
    F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.v479103 _
  obtain ⟨q, hq, hI⟩ := w078311 S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.v391426 _) hI (smul_ne_zero hq' hS) y

theorem w451035.w720757 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.v974137 O → F.val (w156992 S id) ≤ F.val (w156992 T id)) : w451035 O S T := by
  inhabit V
  exact OrderDual.w475622 hT h0 h

end w357961
