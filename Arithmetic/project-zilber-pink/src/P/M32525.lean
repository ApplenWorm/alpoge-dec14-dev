import P.M21608
import P.M45632
import P.M20983

set_option autoImplicit false
namespace w228282.w205746
open w228282.w642562

structure w130799 : Prop where
  h0 : v019152
  h1 : v998734
  n1 : w966260
  w570428 : v461021
  nz : w418755
  p1 : w047994
  w182631 : w239012
  rel : w243048
  w087246 : w413276
  w358612 : w904834
  w274081 : w715018
  w983981 : w524528
  w683382 : w554999
  pt : v441779
  dg : w705812
  c1 : v739701
  c2 : w171972
  w285836 : w802464
  beta : w205746.w707241

theorem w084476 (x : Ext) (h : w130799) : w110939 :=
  w611457 x h.h0 h.h1 h.w274081 h.beta h.c2 (w022702 x) (w060591 x) h.w285836 (w109037 x h.h0 h.h1 h.n1 h.w983981 h.w683382 h.pt h.dg
    (w072722 h.h0 h.h1 h.n1 h.w570428 h.nz h.w182631 (w105579 h.h1 h.p1 h.w087246) h.w358612 h.rel) (w635558 x) (w624824 x) h.c1)

theorem w764927 (x : Ext) : w460226 := w442039 x (w060591 x)

end w228282.w205746
