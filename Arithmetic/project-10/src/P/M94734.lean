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
  rw [v758105, (w304560 h hc z).2.1]
  ring

theorem w336074 (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) : w225675 (proj 𝒦 z) ≤ w225675 z :=
  (sq_le_sq₀ (w603083 _) (w603083 _)).1 (by rw [w508567 h hc]; exact sub_le_self _ (sq_nonneg _))

omit [v767560 X] in
theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem w342624 (x y : X) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  simpa [w225675] using w933315 x y 0 0

theorem w638849 (h : w848504 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (w041845 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * w225675 g ^ 2 - κ * w225675 g ≤ w530770 u g) : ϱ ^ 2 * w225675 g ^ 2 - 2 * κ * ϱ * w225675 g ≤ w225675 (proj 𝒦 u) ^ 2 := by
  have up : w530770 u g ≤ w225675 (proj 𝒦 u) * w225675 g :=
    ((w304560 h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (w248048 _ _))
  rcases (w603083 g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * w225675 g - κ ≤ w225675 (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * w225675 g := by positivity
  rcases le_total (ϱ * w225675 g) κ with hle | hle
  · nlinarith [sq_nonneg (w225675 (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : w058570 K} {Γ : Type}

theorem w136977 (W : w058570 K) : v296260 (W.M.Sub Unit) = 1 := W.mass

theorem w979750 (x : W.M.F) : dist x.w219048 x = |x.v463997| := by
  rw [w560912.w219048, w560912.w287306 (w136977 W), abs_neg]

theorem w646289 (Z : w131897 → Γ) (x y : W.M.F) : dist (w831599 Z x) (w831599 Z y) ≤ dist x y := by
  simpa [w831599] using (w576907 ((w140289 Z).1.w014900 (w140289 Z).2)).dist_le_mul x y

theorem w348128 (Z : w131897 → Γ) (x : W.M.F) : v050344 Z (w831599 Z x) := (w304560 (w140289 Z).1 (w140289 Z).2 x).1

theorem w457976 (Z : w131897 → Γ) {x : W.M.F} (hx : x.v463997 = 0) : (w831599 Z x).v463997 = 0 := by
  have fix : v050344 Z (w831599 Z x).w219048 := fun g hg => by
    rw [w560912.w219048, W.v050755, W.w136304, ← W.v050755, w348128 Z x g hg]
  have w305471 : dist x (w831599 Z x).w219048 ≤ dist x (w831599 Z x) := by
    rw [dist_comm, dist_comm x]
    exact (w473092 (w136977 W) _ hx).1
  have e : (w831599 Z x).w219048 = w831599 Z x := w024543 ((w140289 Z).1.w014900 (w140289 Z).2) fix w305471
  rw [← e, w560912.w432460 (w136977 W)]

theorem w188791 {A : v746865} (u : A.M.F) : w225675 (w962033 u) ≤ |u.v463997| := by
  obtain ⟨inv, self, -⟩ := w304560 (X := A.M.F) w070370.1 w070370.2 u
  change w530770 u (w962033 u) = w225675 (w962033 u) ^ 2 at self
  have w219048 : w530770 u.w219048 (w962033 u) ≤ 0 := w518011 (w560912.w432460 (w136977 _) u) _ inv
  rw [w560912.w219048, w560912.w129695, self] at w219048
  have mean : u.v463997 * (w962033 u).v463997 ≤ |u.v463997| * w225675 (w962033 u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (w560912.w446041 (w136977 _) _) (abs_nonneg _)
  rcases (w603083 (w962033 u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end w357961.w080701.v155653
