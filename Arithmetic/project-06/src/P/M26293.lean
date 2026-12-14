import P.M35633
import P.M90569
import P.M08205
import P.M18308

namespace w439130.V.w121505
open w439130.V.w052580 w439130.v875870
open w351061 (w719260)

theorem w818360 : w333684 :=
  have k := w401161
  have transfer := w267286 k.w683356 w564485.reg w564485.w399135
  w454510 k.w683356 k.dual w564485.reg w365576 (k.w474366 w598358)
    (w793031 w564485.reg w564485.dependent) w810432 (w722232 w564485.reg w564485.linear)
    (w374428 k.w683356 w564485.reg transfer) (w938299 k.w683356 w564485.reg w564485.linear transfer)
    (w140572 k.w683356 w650604.w620917 w650604.bounded w650604.root w564485.reg w564485.dependent transfer)
    (w623228 k.w683356 w564485.reg w564485.linear w564485.dependent)

theorem w514020 : w743597 := by
  have root : w618655.w805659.w210951 (v817492.w522146 0)^[9] := w650604.root 0 _ _ ⟨(w650604.w620917 0).1, fun _ => le_rfl⟩
  have frames := v819083.w293031
  unfold v819083.w864398 at frames
  have h := w818360 _ _ (w632948 w650604.bounded root frames)
  beta_reduce at h
  unfold w743597 w752950
  exact w656288 (X := fun g j => w719260 3 (10 ^ 15 * (w333433 (v817492.w522146 0)^[9] g (w456168 g j) + 1) ^ 5))
    (Z := fun g _ => w719260 3 (w353121 g 3)) (T := fun g _ => w719260 4 (w353121 g 4)) h

theorem w311551 : w389178 :=
  have atlas := w918162 w934060 w157202 w021581
    (w496060 w021581)
  have poly := w713072 w538559
  w981014 w538559 atlas
    (w346958 (w855691 w673138 w831452) atlas w401161.dual
      w868899) w401161.dual w618598 w052696 poly
    (w295738 w538559 poly w933538) w299733 w289463.2
    (c := fun g => w752950 g g) w514020.w395759

theorem w610246 : w794759 :=
  w011215 (w816490 w538559) w299733
    (w441279 w538559) w311551

end w439130.V.w121505
