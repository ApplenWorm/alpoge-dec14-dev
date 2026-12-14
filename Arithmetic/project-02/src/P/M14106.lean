import P.M02877
import P.M00055
import P.M13897

namespace w439130.w705092.w494574
open V V.w618655 v211053 w374723

theorem w413634 (w812168 : w520644) (w833226 : w925072) : w855058 (w126701^[13] (ack 4)^[5]) w265161 := by
  have h := w075683.w812168 10
  have height := Cone.w627043 w374723.w652370 Cone.w652370 w075683 Cone.w902838
    w121505.w293031.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize w126701^[10] (ack 4)^[5] = G at h height
  exact fun _ le => w867106 v746865.w477828 w833226
    ⟨h.w126701.w126701, fun s => (h.w126701.w126701.w111181 (i := 1) (by norm_num) s).trans (le s)⟩ (w812168 G h height)

theorem w115589 (s : ℕ) : w126701^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (w069405 (fun _ => le_rfl) 14 s).trans (w120644 18 5 s)

end w439130.w705092.w494574
