module

public import P.M08430
public import P.M25131
public import P.M07723
public import P.M88122

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace v750023

variable {h : v166225 L} {p : v921748 L} (s : v750023 h p)

def w683382 : v640539 L (𝓞 L) h.W.M p.1.P p.1.v113605 :=
  ((h.w683382 p).w340776 s.v749107.pt.1 s.w296547.2).comp (v879687 (w203095 h.toExt))
    (w971034 (w203095 h.toExt))

def v089970 : s.w683382.T.w696799 (w354531 v642603) := w450137 s.w296547.2 (h.w167406 p) v602423 s.v062926

theorem w774904 (g : w354531 v642603) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.v089970.app g (s.w683382.w199037 S) = s.w683382.w199037 ((h.W.act.hom g).app κ S) := by
  have hΛ := s.w296547.2
  have hcp : (v879687 (w203095 h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (v602423 g)).app κ ((v879687 (w203095 h.toExt)).app κ S) :=
    (w971672 h.W (w203095 h.toExt)).choose_spec.2.2 g S
  show (h.w167406 p).app (v602423 g) (w747904 hΛ ((h.w683382 p).w199037 ((v879687 (w203095 h.toExt)).app κ S))) =
    w747904 hΛ ((h.w683382 p).w199037 ((v879687 (w203095 h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.w774904 p (v602423 g)]
  have hX : (h.w683382 p).w199037 ((v879687 (w203095 h.toExt)).app κ S) ∈ (h.w683382 p).T.C κ :=
    ((h.w683382 p).w087250 _).1.1
  unfold w747904
  rw [(h.w167406 p).v467638 (v602423 g) ((h.w683382 p).T.w455080 κ (w112326 hΛ κ)) ((h.w683382 p).T.w647272 _ _ hX),
    (h.w167406 p).w857491 (v602423 g) _ _ hX, w887529 hΛ (h.w167406 p) (s.v062926 g) κ]

theorem w956883 (g : w354531 v642603) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.w683382.T.C κ, s.v089970.app g (s.w683382.v847465 t S) = s.w683382.v847465 t (s.v089970.app g S) := by
  intro S hS
  exact h.w956883 p (v602423 g) t S hS

theorem w242266 : ∃ (R : w322504.{0} (w637941 p.1.P)) (Z : w507421 s.w683382 p.1.ι R) (w604354 : w322504.w696799 (w354531 v642603) R),
    ∀ (g : w354531 v642603) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (w604354.hom g).app κ (Z.red S) := by
  haveI : p.1.v113605.IsMaximal := (w791498 (p.1.P : ℕ) p.1.ι).1
  exact w280025 s.w683382 p.1.ι rfl s.v089970 (⟨h.W.act, h.W.w610832⟩ : w322504.w696799 (w354531 v642603) h.W.M)
    s.w774904 s.w956883

def v187697 (y : h.W.M.F) : ℝ := (h.v485645 p).b ((w590413 h.toExt).φ y.w219048) s.v749107

namespace w258863

theorem w690884 {y : h.W.M.F} (hy : y.v463997 = 0) : y.w219048 = y := by
  unfold w560912.w219048
  rw [hy, neg_zero, w560912.w352774]

theorem w785768 (y : h.W.M.F) (c : ℝ) :
    (w590413 h.toExt).φ (y.v933416 c) = ((w590413 h.toExt).φ y).v933416 c :=
  w560912.w014939 dense_univ fun a _ => by
    simp only [w590413, w857936, w322504.w829031, w560912.w328518]

theorem w777976 (y : h.W.M.F) (n : (h.v485645 p).T.tow738040.X) :
    (h.v485645 p).b ((w590413 h.toExt).φ y.w219048) n = (h.v485645 p).b ((w590413 h.toExt).φ y) n := by
  have e : y.w219048 = y.v933416 (-y.v463997) := rfl
  rw [e, w785768]
  have := (h.v485645 p).w110835 1 (-y.v463997) ((w590413 h.toExt).φ y) n
  simpa using this

theorem w842705 {n : s.w683382.v485645.T.tow738040.X} (hn : s.w683382.v485645.w907786 n = 0) :
    (h.v485645 p).w907786 (v159054 s.w296547.2 n) = 0 := by
  have hΛ : (h.w683382 p).T.tow738040.w907786 s.v749107.pt.1 = 0 := s.w296547.1
  have e : ((h.w683382 p).T.w340776 s.v749107.pt.1 s.w296547.2).tow738040.w907786 n.pt.1 = 0 := hn
  rw [w001135 s.w296547.2 n.pt.2, hΛ] at e
  have ht : (v159054 s.w296547.2 n).pt.1 = n.pt.1 := w289516 s.w296547.2 n
  show (h.w683382 p).T.tow738040.w907786 (v159054 s.w296547.2 n).pt.1 = 0
  calc (h.w683382 p).T.tow738040.w907786 (v159054 s.w296547.2 n).pt.1 = (h.w683382 p).T.tow738040.w907786 n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem w279119 (y : h.W.M.F) {n : s.w683382.v485645.T.tow738040.X} (hn : s.w683382.v485645.w907786 n = 0) :
    s.w683382.v485645.b y n = (h.v485645 p).b ((w590413 h.toExt).φ y) (v159054 s.w296547.2 n) -
      (h.v485645 p).b ((w590413 h.toExt).φ y) s.v749107 := by
  have e1 := w711558 ((h.w683382 p).w340776 s.v749107.pt.1 s.w296547.2) (v879687 (w203095 h.toExt))
    (w971034 (w203095 h.toExt)) y n
  have e2 := w147808 s.w296547.2 s.w296547.1 ((w590413 h.toExt).φ y) (w842705 s hn)
  have w694113 : (v159054 s.w296547.2).symm (v159054 s.w296547.2 n) = n := (v159054 s.w296547.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.w683382 p).w340776 s.v749107.pt.1 s.w296547.2).v485645.b ((w590413 h.toExt).φ y)) w694113.symm

end w258863

theorem v532100 : ∀ x x' : w142571 v642603, x.v818032 → x'.v818032 → w560912.w880964 (h.W.F x) (h.W.F x') →
    ∀ n : s.w683382.v485645.T.tow738040.X, s.w683382.v485645.w907786 n = 0 →
      s.w683382.v485645.b (h.W.F x) n + s.w683382.v485645.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' w339905 n hn
  rw [w258863.w279119 s _ hn, w258863.w279119 s _ hn]
  have h1 := w593590 (h := h) (p := p) hx hx' w339905 _ (w258863.w842705 s hn)
  have h2 := s.w740400 hx hx' w339905
  linarith

theorem w926947 (g : w354531 v642603) (y : h.W.M.F) : s.v187697 (g • y) = s.v187697 y := by
  have e1 : (g • y).w219048 = g • y.w219048 := by
    rw [w058570.v050755, w058570.v050755]
    unfold w560912.w219048
    rw [h.W.w136304, h.W.w882102]
  have e2 : (w590413 h.toExt).φ (g • y.w219048) = v602423 g • (w590413 h.toExt).φ y.w219048 :=
    w592953 _ g y.w219048
  have hfix : (h.w167406 p).w640331 (v602423 g) s.v749107 = s.v749107 := v887503.ext (Subtype.ext (s.v062926 g))
  have := v166225.w115964 h p (v602423 g) ((w590413 h.toExt).φ y.w219048) s.v749107
  rw [hfix] at this
  unfold v187697
  rw [e1, e2, w058570.v050755]
  exact this

theorem w665885 (y y' : h.W.M.F) (hy : y.v463997 = 0) (hy' : y'.v463997 = 0) :
    |s.v187697 y - s.v187697 y'| ≤ dist y y' * s.v725453 := by
  unfold v187697
  rw [w258863.w690884 hy, w258863.w690884 hy']
  set a := (w590413 h.toExt).φ y
  set a' := (w590413 h.toExt).φ y'
  have hl := ((h.v485645 p).w453492 a a').2.2.2.2 s.v749107 v887503.o s.w296547.1 (h.v485645 p).w464316
  simp only [w877358.w206923, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (w857936 _ y) (w857936 _ y') = dist y y'
    exact (w322504.w483992 _ (fun A => w971034 (w203095 h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.w219048 a'.w219048 ≤ dist y y' := by
    have e := w560912.w633724 (h.v485645 p).w136977 a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.w219048) (y := a'.w219048), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.v463997 - a'.v463997)]
  have hd : dist s.v749107 v887503.o ≤ s.v725453 := s.w311679
  calc _ ≤ dist a.w219048 a'.w219048 * dist s.v749107 v887503.o := hl
    _ ≤ dist y y' * s.v725453 :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem w096414 : s.v187697 0 = 0 := by
  have e : (w590413 h.toExt).φ (0 : h.W.M.F) = 0 :=
    w322504.w608777 _ (fun A => w971034 (w203095 h.toExt) Unit A)
  have h0 : (h.v485645 p).b ((w590413 h.toExt).φ 0) s.v749107 = 0 := by
    rw [e]
    exact w045717 s.w296547.1
  exact (w258863.w777976 (p := p) 0 s.v749107).trans h0

theorem w857930 (y : h.W.M.F) (hy : y.v463997 = 0) : -(w225675 (w962033 y) * s.v725453) ≤ s.v187697 y := by
  unfold v187697
  rw [w258863.w690884 hy]
  exact s.w970292 hy

theorem w525156 (y : h.W.M.F) : s.v187697 y = s.v187697 y.w219048 := by
  unfold v187697
  rw [w560912.w549154 (h.v485645 p).w136977]

theorem v796793 : ∀ n' : s.w683382.v485645.T.tow738040.X, s.w683382.v485645.w907786 n' = 0 →
    ∃ n : (h.v485645 p).T.tow738040.X, (h.v485645 p).w907786 n = 0 ∧
      ∀ y : h.W.M.F, (h.v485645 p).b ((w590413 h.toExt).φ y) n = s.v187697 y + s.w683382.v485645.b y n' := by
  intro n' hn'
  refine ⟨v159054 s.w296547.2 n', w258863.w842705 s hn', fun y => ?_⟩
  have ho : s.v187697 y = (h.v485645 p).b ((w590413 h.toExt).φ y) s.v749107 := w258863.w777976 (p := p) y s.v749107
  rw [w258863.w279119 s y hn', ho]
  ring

def v963957 : w379801 h (w590413 h.toExt) p where
  w683382 := s.w683382
  R := s.w242266.choose
  res := s.w242266.choose_spec.choose
  w167406 := s.v089970
  w774904 := s.w774904
  w956883 := s.w956883
  w399316 := s.w242266.choose_spec.choose_spec.choose
  w009409 := s.w242266.choose_spec.choose_spec.choose_spec
  line := s.v532100
  len := s.v725453
  w017880 := s.w017880
  off := s.v187697
  w926947 := s.w926947
  w665885 := s.w665885
  w096414 := s.w096414
  w857930 := s.w857930
  w525156 := s.w525156
  link := s.v796793

theorem w171285 : s.v963957.len = s.v725453 := rfl

theorem w062577 : s.v963957.w683382 = s.w683382 := rfl

theorem w262975 (z : h.W.M.F) :
    v159054 s.w296547.2 (s.v963957.v885041 z) = w617739 (h.w683382 p) s.v749107 ((w590413 h.toExt).φ z) := by
  rw [w076727 s.w296547.2]
  exact congrArg (v159054 s.w296547.2) (w008130 ((h.w683382 p).w340776 s.v749107.pt.1 s.w296547.2)
    (v879687 (w203095 h.toExt)) (w971034 (w203095 h.toExt)) z)

theorem w782472 (y : h.W.M.F) {m : s.v963957.X} (hm : s.v963957.w907786 m = 0) :
    s.v963957.b y m = (v640539.w435195 (h.w683382 p)).w464261 s.v749107 ((w590413 h.toExt).φ y) (v159054 s.w296547.2 m) := by
  exact w258863.w279119 s y hm

end v750023

end w920300.w196431
