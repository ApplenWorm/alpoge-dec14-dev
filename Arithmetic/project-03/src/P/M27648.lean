module
public import P.M67376
public import P.M26762
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

theorem w298983 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) : w096935 g M :=
  ⟨w105779 hL, w914698 hL, w047631 g M,
    w710795 hL, w502087 hL.v585129⟩

theorem w944900 (h : w005582) : w577392 := by
  intro g
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM hle h4 => w298983 (w140021 M hle hM h4)⟩

end w439130.w611278
