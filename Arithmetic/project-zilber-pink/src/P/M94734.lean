module

public import P.M08541
public import P.M62551
public import P.M88122
import P.M77897
import P.M00188

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w080701.v155653
open w903466 v767560

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X}
theorem w508567 (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) :
    w225675 (proj 𝒦 z) ^ 2 = w225675 z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (w304560 h hc z).2.1
  rw [w903466.w530770] at e
  linarith
theorem w336074 (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) : w225675 (proj 𝒦 z) ≤ w225675 z :=
  by nlinarith [w508567 h hc z, w603083 z, w603083 (proj 𝒦 z)]
omit [v767560 X] in
theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := by
  unfold w903466.w225675
  linarith [dist_triangle x y 0]
theorem w342624 (x y : X) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y :=
  by nlinarith [w909958 x y, (abs_le.1 (w248048 x y)).2, w603083 x, w603083 y]
theorem w638849 (h : w848504 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (w041845 : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * w225675 g ^ 2 - κ * w225675 g ≤ w530770 u g) :
    ϱ ^ 2 * w225675 g ^ 2 - 2 * κ * ϱ * w225675 g ≤ w225675 (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((w304560 h hc u).2.2.1 g hg).trans
    (abs_le.1 (w248048 (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l w041845, sq_nonneg (w225675 (proj 𝒦 u) - ϱ * w225675 g)]

end Cone

variable {K : Type} [Field K] {W : w058570 K} {Γ : Type}
theorem w136977 (W : w058570 K) : v296260 (W.M.Sub Unit) = 1 := W.mass
theorem w979750 (x : W.M.F) : dist x.w219048 x = |x.v463997| := by
  have e := w560912.w633724 (w136977 W) x.w219048 x
  rw [w560912.w549154 (w136977 W), dist_self, w560912.w432460 (w136977 W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem w646289 (Z : w131897 → Γ) (x y : W.M.F) : dist (w831599 Z x) (w831599 Z y) ≤ dist x y := by
  simpa [w831599] using (w576907 ((w140289 (X := W.M.F) Z).1.w014900 (w140289 Z).2)).dist_le_mul x y
theorem w348128 (Z : w131897 → Γ) (x : W.M.F) : v050344 Z (w831599 Z x) :=
  (w304560 (w140289 Z).1 (w140289 Z).2 x).1
theorem w457976 (Z : w131897 → Γ) {x : W.M.F} (hx : x.v463997 = 0) : (w831599 Z x).v463997 = 0 := by
  have hm := w136977 W
  have fix : v050344 Z (w831599 Z x).w219048 := fun g hg =>
    congrArg (fun y : W.M.F => y.v933416 (-(w831599 Z x).v463997)) (w348128 Z x g hg)
  have e₁ := w560912.w633724 hm x (w831599 Z x)
  have e₂ := w560912.w633724 hm x (w831599 Z x).w219048
  rw [w560912.w549154 hm, w560912.w432460 hm] at e₂
  have d : dist x (w831599 Z x).w219048 ≤ dist x (w831599 Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (w831599 Z x).v463997]) dist_nonneg).2
  have e : (w831599 Z x).w219048 = w831599 Z x := w024543 ((w140289 Z).1.w014900 (w140289 Z).2) fix d
  rw [← e]
  exact w560912.w432460 hm _
theorem w188791 {A : v746865} (u : A.M.F) : w225675 (w962033 u) ≤ |u.v463997| := by
  have hm := w136977 A.tow058570
  obtain ⟨mem, self, -⟩ := w304560 (w070370 (X := A.M.F)).1 w070370.2 u
  change w530770 u (w962033 u) = w225675 (w962033 u) ^ 2 at self
  have c : (w962033 u).w219048 = 0 := A.w197363 _ fun g => mem g
  have n := w560912.w643623 hm (w962033 u)
  have i := w560912.w401340 hm u (w962033 u)
  rw [c, w903466.w986523] at n
  rw [c, w087532] at i
  have a := (pow_left_inj₀ (abs_nonneg (w962033 u).v463997) (w603083 (w962033 u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.v463997 (w962033 u).v463997, le_abs_self (u.v463997 * (w962033 u).v463997), w603083 (w962033 u),
    abs_nonneg u.v463997]

end w357961.w080701.v155653
