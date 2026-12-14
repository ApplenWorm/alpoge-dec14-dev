import P.M86246
import P.M58958
import P.M78429
import P.M55636
import P.M55359
import P.M83234
import P.M68574
import P.M85732
import P.M92417
import P.M99776
import P.M86504
import P.M20268
import P.M25757
import P.M80889
import P.M15695
import P.M56796
import P.M57370
import P.M92035
import P.M20992
import P.M12989
import P.M31518
import P.M24602
import P.M82603
import P.M60818
import P.M95936
import P.M85991
import P.M21509
import P.M12087
import P.M37666
import P.M63214
import P.M58177
import P.M43481

namespace w439130.w276051.w791733

open w439130.V.w618655

theorem w949426 (G G' : ℕ → ℕ) (h : v383889 3 G G') : v074912.v602443 G' :=
  w634007 v074912.w399050 v074912.w856862 v074912.w128818 v074912.w523646 v074912.w096824 v074912.w043554
    v074912.w198417 v074912.w351493 v074912.w681519 v074912.w180071 v074912.w932055 v074912.w103264 v074912.w001969
    v074912.w382330 v074912.w469906 v074912.w510258 v074912.w058427 v074912.w138827 v074912.w906852
    v074912.w172511 v074912.w985522 G G' h

open w439130.w364882 in
theorem w564485 : v483322 := w364882.w564485 w949426 v074912.w138827 w056416.w109543

open w439130.w250134.w618655 in
theorem w151989 {G : ℕ → ℕ} (h : w767388 G) : w855058 (w126701 (w126701 G)) w815477 := by
  have de := h.w858901 0 fun _ k => w006193 w965733 _ _ k
  have no := h.w858901 0 fun _ k => w545314 _ _ k
  have w621253 := h.w858901 0 fun _ k => w599302 _ _ k
  have tr := h.w858901 1 fun _ k => w266450 _ _ k (de.at h 1) (no.at h 1)
  have st := h.w858901 1 fun _ k => w885240 _ _ k (de.at h 1) (no.at h 1) (w621253.at h 1)
  exact h.w126701.w049585 fun _ k =>
    w759685 w094827 _ _ k ((tr.next h).at h.w126701 0) ((st.next h).at h.w126701 0)

end w439130.w276051.w791733
