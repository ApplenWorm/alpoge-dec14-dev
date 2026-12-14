module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655.v074912
variable {G : ℕ → ℕ}

namespace v602443
variable (h : v602443 G)
include h

theorem w496484 : v074912.w353828 G := h.1

theorem w129731 : v074912.v801307 G := h.2.1

theorem dependent : v074912.v834387 G := h.2.2.1

theorem v187407 : v074912.v687292 G := h.2.2.2.2.2.2.2.1

theorem norm : v074912.v047363 G := h.2.2.2.2.2.2.2.2.1

theorem v508129 : v074912.v961944 G := h.2.2.2.2.2.2.2.2.2.1

theorem v950772 : v074912.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end v602443

namespace w353828
variable (h : v074912.w353828 G) {E : w198150} {g : ℕ} {a : E.K}
include h

theorem v308409 (ha : w854558 g E.y a) : w854558 (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem v456241 (ha : w854558 g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    w854558 (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end w353828

end w439130.V.w618655.v074912
