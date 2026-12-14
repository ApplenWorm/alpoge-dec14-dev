import P.M11845
import P.M13580
import P.M22828
import P.M09580
import P.M03415
import P.M56403
import P.M74058
import P.M03589
import P.M16748

namespace w439130.w285463
open w705092

def w680429 : Prop := ∀ s : ℕ,
  (∀ n ≤ s, w341530 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → w212658 g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      w685212 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    w199020 g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ w036227 g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def w128231 : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  w944474 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def w456057 : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → w261524 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → w261524 g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem w721169 (line : v531393) (point : w541206.w892881) (pair : w069924) :
    w680429 := fun s =>
  ⟨fun n le => w602500 w067306 w510766 v746865.w477828 (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨w305171 w067306 w510766 pos (point s g pos le),
        w193641 w067306 w510766 pos ((w113691.w267110 _ _ _ _).1
          (w738162.w652370.top w541206.v476208.v205952 g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨w288241 w067306 w510766 pos (pair s g n pos le).2,
        w482895 w067306 w510766 pos (w494574.v383891.v357201.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem w670620 : w680429 := w721169 w705092.v178587 w526077 w216525

theorem w285260 : w128231 := fun s g n pos le =>
  ((w629440.w968687 _ _ _ 0 _).2 n).2 (((w670620 s).2 g pos).2 n le).2

theorem w211664 : w456057 := fun s n =>
  ⟨fun two le => (w884584 n two).1 s _ _ ((w670620 s).1 n le),
    fun g pos le => w153940 g n s _ _ pos (((w670620 s).2 g pos).2 n le).1⟩

end w439130.w285463
