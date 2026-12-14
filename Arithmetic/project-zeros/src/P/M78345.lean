module

public import P.M26387
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w390160

theorem w021584 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : w844553 p} (huv : u.v341837 n v)
    (hvw : v.v341837 n w) : u.v341837 n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end w390160

theorem w694103 : w390160 := by
  intro w941772 w208568 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := w208568 p m w hw
  exact (w941772 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (w390160.w021584 huw hc))

end w920300.w296662.w565755.v084879
