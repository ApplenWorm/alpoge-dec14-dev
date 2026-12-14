import P.M12264
import P.M57016
import P.M94351
import P.M98984
import P.M96475
import P.M28363
import P.M44536
import P.M75264
import P.M42263
import P.M03589

namespace w439130.w285463
open w705092

def w075803 : Prop := ∀ s : ℕ,
  (∀ n ≤ s, w341530 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (w906611 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → w212658 g s (1 / (s + 1)) (w906611 22 s) ∧
      w685212 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (w906611 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    w199020 g n s (1 / (s + 1)) (w906611 23 s) ∧ w036227 g n s (1 / (s + 1)) (w906611 23 s + 4 * s)

def w854031 : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → w944474 g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (w906611 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → w944474 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (w906611 23 s + 4 * s)

def w289127 : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ w944474 (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ w944474 g 0 r c' c B

theorem w014380 : w815443 = w906611 24 := by
  rw [w815443, w906611]

theorem w963095 (T : w798481) (U : w578518) : w075803 := fun s =>
  ⟨fun n le => w602500 T U v746865.w477828 (by positivity)
      (w014380 ▸ (w487505.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨w305171 T U pos (w097608.2 s g pos le),
        w193641 T U pos ((w113691.w267110 _ _ _ _).1 (w485762 s g pos le))⟩,
      fun n le => ⟨w288241 T U pos (w754460.2 s g n pos le).2,
        w482895 T U pos (w470315 s g n pos le)⟩⟩⟩

theorem w666987 (T : w798481) (U : w578518) : w814531 ∧ w564828 :=
  ⟨w018220 T U v746865.w477828 w705092.w771921.1 w705092.w771921.2.1,
    w388078 T Field.w084354.v037707 w113691.w770915⟩

theorem w197651 (T : w798481) (U : w578518) (V : w543883) : w854031 ∧ w289127 :=
  ⟨fun s g pos => ⟨fun le => (V.w968687 _ _ _ _ _).1.2 (((w963095 T U s).2 g pos).1 le).2,
      fun n le => ((V.w968687 _ _ _ 0 _).2 n).2 (((w963095 T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (w666987 T U).2.1 n pos c hc c' B ((V.w968687 _ _ _ _ _).1.1 h),
      fun g r hg hr h => (w666987 T U).2.2 g r hg hr c hc c' B ((V.w968687 _ _ _ _ _).1.1 h)⟩⟩

theorem w814480 (T : w798481) (U : w578518) : w710469 ∧ w014805 :=
  ⟨w150724 T Field.w084354.v037707 w143598 w705092.w647942,
    w324781 T U Field.w084354.v037707 w640269 w705092.w647942⟩

end w439130.w285463
