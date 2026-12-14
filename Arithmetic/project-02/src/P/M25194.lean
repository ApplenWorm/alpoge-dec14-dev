import P.M77279
import P.M93742
import P.M98780
import P.M31601
import P.M11986

namespace w439130.w534333
open w351061 w439130.V w439130.V.w052580 w439130.v262029.w374723.w410618

theorem v480369 : w486896 where
  w363672 := v651840.w873343 v651840.w925191 v651840.w810044 v651840.w865944
  closure := v651840.w165058
  dual := w850248.w130639
  monic := w618655.Field.w686574
  count := w874488.w184405
  trdeg := w054796
  basis := w563051
  evaluation := w665327

theorem w507086 (p : w836271) : w451509 :=
  w034730 v875870.w519636 w117275.w519636 w329409.w652370 v875870.v160903 v875870.w604267.w895089 v480369 p
    w701540 w394067

theorem w941856 (g : ℕ) : w958404 g ≤ ack 17 (g + 5) := w117275.w197047 3 g

theorem w519074 {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : w056610.w369756 P m k u f) (i : Fin N) : w287141 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem w684304 {P : Pair} {m k : ℕ} {f : P.K} (h : P.w248041 m k f) :
    w287141 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := w056610.w067544 P m k 1 (fun _ => f) fun _ => h
  w519074 hu 0

end w439130.w534333
