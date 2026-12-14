import P.M66795
import P.M64596

noncomputable section
namespace w439130.w873140
open w357961 w439130.E

variable {T : w673368} {s : w560388.w816080} {m : ℕ}

theorem w510588 (h : w541061.v724991 T s m) : w403962.w300987.w038599 T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.w098071⟩

def w144041 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : w403962.w300987.w175935 T s m dp w ε) : w541061.w182208 T s m dp w ε where
  𝔏 := L.carrier
  rk := L.w713404
  val := L.value
  Ψ := L.slope
  io := L.w351697
  w899098 := L.w117465
  w599941 := L.w268067
  w101339 := L.w775172
  w699220 := L.w410276
  w315026 := L.w771415
  w144267 := L.w380848
  top := L.w161788
  w853319 := L.w573106
  w983705 := L.w526573
  con := L.w582169
  w060706 := L.liouville

def w614095 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : w541061.w182208 T s m dp w ε) : w403962.w300987.w175935 T s m dp w ε where
  carrier := L.𝔏
  w713404 := L.rk
  value := L.val
  slope := L.Ψ
  w351697 := L.io
  w117465 := L.w899098
  w268067 := L.w599941
  w775172 := L.w101339
  w410276 := L.w699220
  w771415 := L.w315026
  w380848 := L.w144267
  w161788 := L.top
  w573106 := L.w853319
  w526573 := L.w983705
  w582169 := L.con
  liouville := L.w060706

end w439130.w873140
