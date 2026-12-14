import P.M45104
import P.M35730

namespace w439130.w705092.w494574

theorem w570755.w441275 (s : w742786.w836271) (e : w303889.w900437) (b : w541206.w304816) (p : w953830) : w570755.w900437 :=
  ⟨e.w357698, e.w340082, e.w474180, e.w670793,
    s.w547350 e.w357698 e.w340082 e.w474180 e.w670793 e.lattice (s.leading e.w474180 e.w670793),
    e.w551642, s.w049599, e.w064923, s.w173104 e.w340082 e.w670793 e.w064923, s.avoid,
    s.w621419 e.w357698 e.w340082 e.w474180 s.avoid s.degenerate,
    s.w013419 e.w357698 e.w340082 e.w670793 e.w064923 s.w235981
      (s.frames e.w357698 e.w340082 e.w474180 e.w670793 e.w832548 e.family), b, p⟩

theorem v074912.w441275 (s : w303889.w836271) (l : v602443) (x : v938478) (e : w303889.w900437) (b : w541206.w304816)
    (p : w953830) : v074912.w900437 := by
  have form := s.w603025 e
  have dual := s.w055158 e (s.w595405 e)
  have finite := s.w510995 l e dual (s.w127987 e)
  exact ⟨e, form, s.w276170 l e form dual finite (s.w096544 l e), s.w870754 l e form dual, s.w961821 e form,
    s.w113644 l (s.w352516 l x) (s.w381626 l) (s.w865282 l (s.tensor l)), s.positive l,
    s.w901120 l e form dual (s.w381626 l) (s.w054537 l e form finite) (s.w290859 l), b, p⟩

end w439130.w705092.w494574
