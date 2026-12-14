module

public import P.M13559
public import P.M40657
public import P.M24216
public import P.M73749
public import P.M19620
public import P.M94378
public import P.M62551
public import P.M50574

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909 w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w775747 {X : Type*} [MetricSpace X] [w903466 X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  w539883.w620398 (by rw [w903466.w889675, w539883.w087532, w539883.w986523]; simp)

theorem w715542 {S : w923560} {D : Type} [Fintype D] [DecidableEq D] (X : w673210 S D) :
    w704569 (X.X 0) (v908891 X.w110366 X.V) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  funext c
  simp [w673210.X, w673210.w627666, w673210.T, h.1, h.2]

theorem w522291 (E : w541013 L) (F : E.w168529) :
    E.S.b F.B (E.S.v885041 (w125063 F)) = E.S.b F.B (E.S.v885041 F.w391006) := by
  have hU : w369767 (v908891 F.X.w110366 (v908891 F.X.V (v908891 F.X.A F.X.U))) := F.X.w405995
  obtain ⟨w911548, w118877, w528062⟩ := w250976.1 hU
  obtain ⟨hV, hAU, w792645⟩ := w250976.1 w118877
  obtain ⟨hA, -, -⟩ := w250976.1 hAU
  have w373432 : w357961.w080701.Indep (v908891 F.X.w110366 F.X.V) (v908891 F.X.A F.X.U) := (Indep.v084743 w528062 w792645).1
  have w277089 : w357961.w080701.Indep (v908891 F.X.w110366 F.X.V) F.X.A := w373432.mono (w656511 _) (w918754 _ _)
  have w023235 : w369767 (v908891 F.X.w110366 F.X.V) :=
    w250976.2 ⟨w911548, hV, w528062.mono (w656511 _) (w918754 _ _)⟩
  have w286148 : w369767 (v908891 F.X.A (v908891 F.X.w110366 F.X.V)) := w250976.2 ⟨hA, w023235, w277089.symm⟩
  obtain ⟨u', hu', w339905, -, w844260⟩ :=
    w920300.w379801.w763920 (h := E.w.tov166225) w286148 (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • w851296 E.w.W F.X.A = 0 := by rw [ht]; exact w775747 _
    rw [show w125063 F = F.w391006 ⊞₂ (F.σ 0).toNNReal • w851296 E.w.W F.X.A from rfl, h0, w360789]
  have hu : v690086.w950391 E.w.tov166225 ((F.σ 0).toNNReal • w851296 E.w.W F.X.A) :=
    ⟨(w142571.F (Setoid.ker F.X.A)).v563462 (F.σ 0).toNNReal,
      w982588.scale (w437213 hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (w437213 hA.1)⟩
  have w966046 : w369767 (F.X.X 0) := by
    have h0 := F.X.w536483 0 (Nat.zero_le _)
    have h1 := (w250976.1 (w250976.1 h0).2.1).1
    exact (w834876.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have w123776 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  have hBN : w521195 F.B := E.ℛ.w252960 (F.X.X 0) w123776 F.w988617.2.2.2.2 w966046
  have w842139 : v050344 (v908891 F.X.w110366 F.X.V) F.B :=
    v050344.mono (E.ℛ.fix (F.X.X 0) w123776 F.w988617.2.2.2.2 w966046) (w715542 F.X)
  have w725509 : Loc F.X.w110366 := w911548.1
  have hres : ∀ j : ℕ, w704569 (E.v163401 (j + 1) F.X.w110366) (v908891 F.X.w110366 F.X.V) := by
    intro j ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    exact congrArg (fun x => w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (E.w.w623945 1 (fun _ => x) ω)) h.1
  have w225570 := (w140289 (X := E.w.W.M.F) (v908891 F.X.w110366 F.X.V)).1
  have w932109 : v050344 (v908891 F.X.w110366 F.X.V) (E.v911147 F.σ F.r F.X.w110366) := by
    refine w225570.w381257 fun j _ => w225570.smul _ _ ?_
    exact v050344.mono (w866599 (w023235.1.w966344 (hres j))) (hres j)
  have w176635 : v050344 (v908891 F.X.w110366 F.X.V) ((F.σ 0).toNNReal • w851296 E.w.W F.X.V) :=
    w225570.smul _ _ (v050344.mono (w866599 hV.1) (w240671 _ _))
  have w563208 : v050344 (v908891 F.X.w110366 F.X.V) F.w391006 := w225570.box _ w932109 _ w176635
  have w133564 := Ext.w038301 E.w.toExt
  have w032601 : w848504 {x : E.w.W.M.F | w521195 x} := ⟨by
      have h0 := w386961 (W := E.w.W) (Loc.w966344 hA.1 (Z' := fun _ : w131897 => ()) (fun _ _ _ => rfl))
      rwa [w246748] at h0, fun c x hx => w133564.2.2 c x hx, fun x hx y hy => w133564.2.1 x y hx hy⟩
  have w716621 : w521195 (E.v911147 F.σ F.r F.X.w110366) :=
    w032601.w381257 fun j _ => w032601.smul _ _ (w386961 (w023235.1.w966344 (hres j)))
  have w294894 : w521195 F.w391006 := w032601.box _ w716621 _ (w032601.smul _ _ (w386961 hV.1))
  have w815496 := w920300.w379801.w345585 E.S hu hu' w339905 (w844260 _ w294894 w563208) (w844260 _ hBN w842139) w294894.v463997 hBN.v463997
  have hip : w530770 F.B ((F.σ 0).toNNReal • w851296 E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.w175832 E.w.toExt
    rw [w539883.w659468, (w075432 w277089 w842139).2, mul_zero]
  rw [show w125063 F = F.w391006 ⊞₂ (F.σ 0).toNNReal • w851296 E.w.W F.X.A from rfl, w815496, hip, add_zero]

end w920300.w541013.w928397

end
