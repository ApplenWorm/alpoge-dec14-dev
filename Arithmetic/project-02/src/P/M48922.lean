import P.M24923
import P.M66415
import P.M83913

namespace w439130.w705092.w303889

theorem w441275 (s : w742786.w836271) (l : v602443) (e : w742786.w900437) (b : w307671) (c : w541206.v476208.v174840)
    (v : Core.w900437) (a : w345582) : w900437 := by
  have w938749 := s.w340082 s.w357698
  have discr := s.w670793 w938749 s.w474180
  have lattice := s.lattice s.w357698
  have leading := s.leading s.w474180 discr
  have family := s.family s.w357698
  have w918602 := s.w918602 l s.w474180
  exact ⟨s.w357698, w938749, s.w474180, discr, lattice, s.w832548 s.w357698 w938749 s.w474180 discr lattice leading,
    family, s.w551642 s.w357698 w938749 s.w474180 discr
      (s.w547350 s.w357698 w938749 s.w474180 discr lattice leading) family, w918602,
    s.w064923 l e b s.w474180 discr w918602, c.w930249.w700253, c.w930249.root, c.w930249.w814691,
    c.normalForm, c.w793905, e.w019635, v.w085301, v.w772576, v.dual, a⟩

end w439130.w705092.w303889
