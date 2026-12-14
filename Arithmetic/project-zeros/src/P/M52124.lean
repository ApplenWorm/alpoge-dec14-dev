module
public import P.M13559
public import P.M40657
public import P.M63302
public import P.M24216
public import P.M94378
public import P.M62551
public import P.M60428
public import P.M28661
public import P.M98724
public import P.M19620

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397.w907917
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909 w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w403238 {E : w541013 L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).v463997 = 0) : (w381257 s u).v463997 = 0 := by
  unfold w381257
  induction s.toList with
  | nil => simp [w560912.w745794]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w560912.w115079, ih, hu, add_zero]

theorem w209782 {E : w541013 L} (F : E.w168529) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have w619423 : Loc (fun ω => (F.X.w110366 ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.w405995.1
  have key : ∀ ω ω', (F.X.w110366 ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.w110366 ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.w627666 i ω = F.X.w627666 i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.w627666 i ω = F.X.w627666 i ω' := fun i => by
      funext c
      simp only [v349236.w785909.w673210.w627666, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold v349236.w785909.w673210.T; rw [h1]
    | succ i ih =>
      funext c
      unfold v349236.w785909.w673210.T
      rw [ih, ha]
  refine ⟨w619423.w966344 fun ω ω' h => ?_, w619423.w966344 fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold v349236.w785909.w673210.δ v349236.w785909.w673210.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold v349236.w785909.w673210.H
    simp only [ha]

theorem w651131 {E : w541013 L} (F : E.w168529) : (w321216 F).v463997 = 0 := by
  refine w403238 _ _ fun j => ?_
  have hm : (w851296 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).v463997 = 0 := (E.w.W.w292090 (w437213 (w209782 F j).1)).1
  rw [w560912.w064075, hm, mul_zero]

theorem w059364 {E : w541013 L} (F : E.w168529) {m : ℕ} (C : w131897 → Fin m) (hC : Loc C) :
    (w883766 F C).v463997 = 0 := by
  unfold w883766
  have hm : (w851296 E.w.W C).v463997 = 0 := (E.w.W.w292090 (w437213 hC)).1
  rw [w560912.w115079, w403238 _ _ fun j => ?_, w560912.w064075, hm, mul_zero, add_zero]
  have hj : (w851296 E.w.W (F.X.H j)).v463997 = 0 := (E.w.W.w292090 (w437213 (w209782 F j).2)).1
  rw [w560912.w064075, hj, mul_zero]

theorem w301710 {E : w541013 L} (F : E.w168529) : F.B.v463997 = 0 := by
  have w966046 : w369767 (F.X.X 0) := by
    have h0 := F.X.w536483 0 (Nat.zero_le _)
    have h1 := (w250976.1 (w250976.1 h0).2.1).1
    exact (w834876.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have w123776 : w733139 E.w E.sc E.w229224 E.B F.m (E.w740982 F.v) :=
    ⟨F.w988617.1, F.w988617.2.1, E.g, E.w654594, E.w989337, F.w988617.2.2.2.1⟩
  exact (E.ℛ.w252960 (F.X.X 0) w123776 F.w988617.2.2.2.2 w966046).v463997

theorem w512171 {E : w541013 L} (F : E.w168529) {m : ℕ} (C : w131897 → Fin m)
    (hU : w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : w704569 C (fun ω => (F.X.V ω, F.X.A ω)))
    (w320070 : w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {w271445 : ℕ} (hr : F.S.r = w271445 + 1) :
    w369767 (fun ω => ((fun i : Fin (w271445 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : w271445 < F.S.r := by omega
  have u1 : w369767 (fun ω => (F.X.v163401 (w271445 + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine w944486.w859778 (v349236.w785909.v949032.w541602 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [w046107.w344230, w046107.w344230]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have w780697 : w369767 (fun ω => ((fun i : Fin (w271445 + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine w944486.w859778 u1 (fun ω ω' => ⟨fun e => v349236.w785909.v873289.w169304 F.X w271445 hj0 ω ω' e,
      fun e => v349236.w785909.v873289.w305066 F.X w271445 hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have w878171 : w369767 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((w250976 (E := F.X.v163401 (w271445 + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have w441061 : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (v349236.w785909.w673210.w943960 F.X ω ω' e) (hC ω ω' e),
      fun e => w320070 ω ω' e⟩
  have hcard := w944486.w921931 w878171 hU w441061
  refine w944486.w859778 w780697 (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((w441061 ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((w441061 ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def w098696 {E : w541013 L} (F : E.w168529) {m : ℕ} (C : w131897 → Fin m) (j : Fin F.S.r) :=
  v908891 (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem w550692 {E : w541013 L} (F : E.w168529) {m : ℕ} (C : w131897 → Fin m) {w271445 : ℕ}
    (hr : F.S.r = w271445 + 1)
    (hu3 : w369767 (fun ω => ((fun i : Fin (w271445 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : w369767 (v908891 (fun ω => (F.X.δ j ω, F.X.H j ω)) (w098696 F C j)) := by
  let e0 : ((Fin (w271445 + 1) → w778835 E.w.D F.S.P) × ((k : Fin F.S.r) → w778835 E.w.D (F.S.w997774 k))) ≃
      ((k : Fin F.S.r) → w778835 E.w.D F.S.P × w778835 E.w.D (F.S.w997774 k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => w778835 E.w.D F.S.P × w778835 E.w.D (F.S.w997774 k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact w063112.w523873 hu3 e

abbrev w800105 {E : w541013 L} (F : E.w168529) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • w851296 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem w358323 {E : w541013 L} (F : E.w168529) {m : ℕ} (C : w131897 → Fin m) {w271445 : ℕ}
    (hr : F.S.r = w271445 + 1)
    (hu3 : w369767 (fun ω => ((fun i : Fin (w271445 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (w274997 : Loc C) (j : Fin F.S.r) :
    v690086.w950391 E.w.tov166225 (w800105 F j) ∧ (w800105 F j).v463997 = 0 ∧ ∃ u' : E.w.W.M.F, v690086.w950391 E.w.tov166225 u' ∧
      w560912.w880964 (w800105 F j) u' ∧ w560912.w746031 (w800105 F j) u' (w883766 F C) ∧
        ∀ i, w560912.w746031 (w800105 F j) u' (w800105 F i) := by
  have hL := w209782 F (j : ℕ)
  refine ⟨v690086.w950391.smul (v690086.w690848 hL.1) _, ?_, ?_⟩
  · have hm : (w851296 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).v463997 = 0 := (E.w.W.w292090 (w437213 hL.1)).1
    rw [w560912.w064075, hm, mul_zero]
  obtain ⟨u', hu', w339905, w759933, w844260⟩ :=
    w920300.w379801.w763920 (h := E.w.tov166225) (w550692 F C hr hu3 j) (F.σ j).toNNReal
  have w133564 := Ext.w038301 E.w.toExt
  have w032601 : w848504 {x : E.w.W.M.F | w521195 x} := ⟨by
      have h0 := w386961 (W := E.w.W) (Loc.w966344 w274997 (Z' := fun _ : w131897 => ()) (fun _ _ _ => rfl))
      rwa [w246748] at h0, fun c x hx => w133564.2.2 c x hx, fun x hx y hy => w133564.2.1 x y hx hy⟩
  have w677895 := (w140289 (X := E.w.W.M.F) (w098696 F C j)).1
  have hK : w848504 {y : E.w.W.M.F | w560912.w746031 (w800105 F j) u' y} :=
    ⟨w844260 0 w032601.zero w677895.zero, fun c x hx => w339905.w426290 hx c,
      fun x hx y hy => w339905.w867545 hx hy⟩
  have w971688 : ∀ i : Fin F.S.r, i ≠ j → w704569 (fun ω => (F.X.δ i ω, F.X.H i ω)) (w098696 F C j) := by
    intro i hij ω ω' h
    simp only [w098696, v908891, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have w279730 : ∀ i : Fin F.S.r, i ≠ j → w704569 (F.X.H i) (w098696 F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (w971688 i hij ω ω' h)
  have w464974 : w704569 C (w098696 F C j) := by
    intro ω ω' h
    simp only [w098696, v908891, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', w339905, ?_, fun i => ?_⟩
  · unfold w883766
    refine hK.box _ (hK.w381257 fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have w467514 := (w209782 F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact w759933 _ (v050344.mono (w866599 w467514) fun ω ω' h => congrArg Prod.snd h)
      · exact w844260 _ (w386961 w467514) (v050344.mono (w866599 w467514) (w279730 i hij))
    · exact w844260 _ (w386961 w274997) (v050344.mono (w866599 w274997) w464974)
  · by_cases hij : i = j
    · subst hij
      exact w339905.w472739
    · have w467514 := (w209782 F (i : ℕ)).1
      exact hK.smul _ _ (w844260 _ (w386961 w467514) (v050344.mono (w866599 w467514) (w971688 i hij)))

theorem w477596 {E : w541013 L} (y : E.w.W.M.F) (hy : y.v463997 = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, v690086.w950391 E.w.tov166225 (u i) ∧ (u i).v463997 = 0 ∧ ∃ u' : E.w.W.M.F, v690086.w950391 E.w.tov166225 u' ∧
      w560912.w880964 (u i) u' ∧ w560912.w746031 (u i) u' y ∧ ∀ j, w560912.w746031 (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.v885041 ((l.map u).foldr (· ⊞₂ ·) 0)) = w530770 y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.v485645.b y (E.S.v485645.v885041 0) = w530770 y 0
      rw [E.S.v485645.w016002, E.S.v485645.w206923, w087532]
  | a :: l => by
      obtain ⟨hu, -, u', hu', w339905, w026327, w058584⟩ := hg a
      have ht : w560912.w746031 (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact w339905.w906249 0
        | cons b l ih => exact w339905.w867545 (w058584 b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
        clear ht
        induction l with
        | nil => exact w560912.w745794
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, w560912.w115079, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [w661912, w920300.w379801.w345585 E.S hu hu' w339905 ht w026327 htm hy, w339905.w828581 ht w026327, w477596 y hy u hg l]

theorem w228681 {E : w541013 L} (F : E.w168529) {m : ℕ} (C : w131897 → Fin m)
    (hU : w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : w704569 C (fun ω => (F.X.V ω, F.X.A ω)))
    (w320070 : w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    w883580.w316019 E.S.v485645 (w883766 F C) (w321216 F) = 0 := by
  classical
  obtain ⟨w271445, hr⟩ : ∃ w271445, F.S.r = w271445 + 1 := ⟨F.S.r - 1, by have := F.S.w879364; omega⟩
  have hu3 := w512171 F C hU hC w320070 hr
  have w274997 : Loc C := hU.1.w966344 fun ω ω' e => congrArg Prod.snd e
  have w895458 := w059364 F C w274997
  have key := w477596 (w883766 F C) w895458 (w800105 F) (w358323 F C hr hu3 w274997) Finset.univ.toList
  unfold w883580.w316019
  rw [sub_eq_zero]
  exact key

end w920300.w541013.w928397.w907917

end
