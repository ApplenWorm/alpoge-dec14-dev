module

public import P.M97387
public import P.M59638
public import P.M27767
public import P.M14894
public import P.M17602
public import P.M98724
public import P.M93060
public import P.M56492
public import P.M87682
public import P.M91284
public import P.M36691
public import P.M07387

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801.w300501
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}
  (S : w379801 h c p)

theorem w102597 {u u' : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (y : h.W.M.F) : w530770 (S.v040221 u) (S.v040221 y) ≤ -w530770 u' y := by
  have hu0 := v690086.w950391.w745794 hu
  have w343311 := v690086.w950391.w745794 hu'
  have hmM : v296260 (h.W.M.Sub Unit) = 1 := S.v485645.w136977
  have w944736 : v296260 (S.R.Sub Unit) = 1 := by rw [w322504.w948958]; exact S.res.w955167
  have w714534 : (S.res.w420401 u).v463997 = 0 := (w507421.w194888 S.res u).1.trans hu0
  have pt : ∀ U : h.W.M.Sub Unit, w530770 (w560912.v777704 (S.res.red U)) (S.res.w420401 u) ≤ -w530770 (w560912.v777704 U) u' := by
    intro U
    have e := w525306 S.res u U
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨x', hx', rfl⟩ := hu'
    have hl := S.line x x' hx hx' w339905 (S.v485645.v885041 (w560912.v777704 U)) (S.v485645.w453492 (w560912.v777704 U) (w560912.v777704 U)).2.1
    have w583709 := (S.v485645.w429547 (h.W.F x') (w560912.v777704 U)).1
    have c1 := w560912.w401340 w944736 (S.res.w420401 (h.W.F x)) (w560912.v777704 (S.res.red U))
    have c2 := w560912.w401340 hmM (h.W.F x') (w560912.v777704 U)
    rw [w714534, zero_mul, sub_zero] at c1
    rw [w343311, zero_mul, sub_zero] at c2
    rw [w044525 (w560912.v777704 (S.res.red U)), w044525 (w560912.v777704 U)]
    change S.v485645.b (h.W.F x) (S.v485645.v885041 (w560912.v777704 U)) + S.v485645.b (h.W.F x') (S.v485645.v885041 (w560912.v777704 U)) ≤ 0 at hl
    linarith
  have ftop : w530770 (w560912.v777704 (S.res.red ⊤)) (S.res.w420401 u) = 0 := by
    rw [S.res.w771813, w560912.w259590, w714534]
  have w193338 : -w530770 (w560912.v777704 (⊤ : h.W.M.Sub Unit)) u' = 0 := by
    rw [w560912.w259590, w343311, neg_zero]
  have fin : ∀ z : h.W.M.F, (Set.range z.step).Finite → w530770 (S.res.w420401 u) (S.res.w420401 z) ≤ -w530770 u' z := by
    intro z hz
    have e1 : w560912.w615686 (fun T => w530770 (w560912.v777704 T) (S.res.w420401 u)) (S.res.w420401 z) =
        w560912.w615686 (fun T => w530770 (w560912.v777704 (S.res.red T)) (S.res.w420401 u)) z := by
      unfold w560912.w615686
      simp only [w507421.w345391, S.res.w771813]
    have e2 : w560912.w615686 (fun T => -w530770 (w560912.v777704 T) u') z = -w560912.w615686 (fun T => w530770 (w560912.v777704 T) u') z := by
      unfold w560912.w615686
      have hr : ∀ a : ℝ, -w530770 (w560912.v777704 (z.step a)) u' - -w530770 (w560912.v777704 ⊤) u' =
          -(w530770 (w560912.v777704 (z.step a)) u' - w530770 (w560912.v777704 ⊤) u') := fun a => by ring
      simp_rw [hr]
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg]
      ring
    have hm := w925553.w416546 (f := fun T => w530770 (w560912.v777704 (S.res.red T)) (S.res.w420401 u))
      (g := fun T => -w530770 (w560912.v777704 T) u')
      (by simp only [w507421.w516836, w560912.w390320, w468558])
      (by simp only [w560912.w390320, w468558, neg_zero]) hz
      (fun a _ => pt (z.step a)) (fun a _ => by simp only [ftop, w193338, sub_zero]; exact pt (z.step a))
    rw [w044525 (S.res.w420401 u), w560912.w911232, e1, w044525 u', w560912.w911232, ← e2]
    exact hm
  show w530770 (S.res.w420401 u) (S.res.w420401 y) ≤ -w530770 u' y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := w225675 u + w225675 u' + 1 with hK
  have hK0 : 0 < K := by have := w603083 u; have := w603083 u'; positivity
  obtain ⟨y₀, hy₀, hfin⟩ := Metric.dense_iff.mp w560912.w524577 y (ε / K) (div_pos hε hK0)
  have hd : dist y₀ y < ε / K := hy₀
  have w579870 : 0 ≤ dist y₀ y := dist_nonneg
  have h0 := fin y₀ hfin
  have h1 := w883580.w000746 (S.res.w420401 y) (S.res.w420401 y₀) (S.res.w420401 u)
  have hdr : dist (S.res.w420401 y) (S.res.w420401 y₀) ≤ dist y₀ y := by
    rw [dist_comm y₀]; exact w507421.w429674 S.res y y₀
  rw [(w507421.w194888 S.res u).2] at h1
  have h2 := w883580.w000746 y y₀ u'
  rw [dist_comm y y₀] at h2
  have w247376 := w603083 u
  have h3 : dist (S.res.w420401 y) (S.res.w420401 y₀) * w225675 u ≤ dist y₀ y * w225675 u := mul_le_mul_of_nonneg_right hdr w247376
  have h4 : dist y₀ y * K ≤ ε := by
    have := mul_le_mul_of_nonneg_left hd.le hK0.le
    rw [mul_div_cancel₀ _ hK0.ne'] at this
    linarith [mul_comm K (dist y₀ y)]
  rw [w044525 (S.res.w420401 u) (S.res.w420401 y), w044525 (S.res.w420401 u) (S.res.w420401 y₀)] at *
  rw [w044525 u' y, w044525 u' y₀] at *
  have h5 : dist y₀ y * K = dist y₀ y * w225675 u + dist y₀ y * w225675 u' + dist y₀ y := by rw [hK]; ring
  have w860464 : w530770 (S.res.w420401 y) (S.res.w420401 u) - w530770 (S.res.w420401 y₀) (S.res.w420401 u) ≤
      dist (S.res.w420401 y) (S.res.w420401 y₀) * w225675 u := h1
  have h2' : w530770 y u' - w530770 y₀ u' ≤ dist y₀ y * w225675 u' := h2
  have w918091 : w530770 (S.res.w420401 y₀) (S.res.w420401 u) ≤ -w530770 y₀ u' := h0
  have s1 : w530770 (S.res.w420401 y) (S.res.w420401 u) ≤ w530770 (S.res.w420401 y₀) (S.res.w420401 u) + dist y₀ y * w225675 u := by
    linarith [w860464, h3]
  have s2 : -w530770 y₀ u' ≤ -w530770 y u' + dist y₀ y * w225675 u' := by linarith [h2']
  have w624511 : dist y₀ y * w225675 u + dist y₀ y * w225675 u' ≤ ε := by linarith [h4, h5, w579870]
  show w530770 (S.res.w420401 y) (S.res.w420401 u) ≤ -w530770 y u' + ε
  linarith [s1, s2, w624511, w918091]

theorem w382473 {u u' : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u') :
    w560912.w880964 (S.v040221 u) (S.v040221 u') := by
  have w573381 : w530770 (S.res.w420401 u) (S.res.w420401 u') ≤ -w530770 u' u' := w102597 S hu hu' w339905 u'
  have hk := (w339905.w584887 u').1 w339905.w190929
  unfold w507421.w420401 at w573381
  have key := (w560912.w023146 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 u u').1
  have e : w530770 (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 u)
      (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 u') = w530770 u u' := by
    rw [w044525 u' u] at hk
    linarith
  show w560912.w880964 (S.res.w420401 u) (S.res.w420401 u')
  unfold w507421.w420401
  exact w339905.v470658 _ _ _ (w560912.w327571 _ _ _ e)

theorem w965826 {u u' y : h.W.M.F} (hu : v690086.w950391 h u) (hu' : v690086.w950391 h u') (w339905 : w560912.w880964 u u')
    (hk : w560912.w746031 u u' y) :
    w560912.w746031 (S.v040221 u) (S.v040221 u') (S.v040221 y) ∧ w530770 (S.v040221 y) (S.v040221 u) = w530770 y u ∧
      S.v040221 (y ⊞₂ u) = S.v040221 y ⊞₂ S.v040221 u := by
  have hr : w560912.w880964 (S.res.w420401 u) (S.res.w420401 u') := w382473 S hu hu' w339905
  show w560912.w746031 (S.res.w420401 u) (S.res.w420401 u') (S.res.w420401 y) ∧ w530770 (S.res.w420401 y) (S.res.w420401 u) = w530770 y u ∧
    S.res.w420401 (y ⊞₂ u) = S.res.w420401 y ⊞₂ S.res.w420401 u
  unfold w507421.w420401 at hr ⊢
  have key : ∀ a b : h.W.M.F, w530770 a b ≤ w530770 (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 a)
      (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 b) :=
    fun a b => (w560912.w023146 _ (fun U => S.res.w884336 U) S.res.w771813 a b).1
  have w532320 := (w339905.w584887 y).1 hk
  have hle := hr.w572674 (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 y)
  have h1 := key y u
  have h2 := key y u'
  have hip : w530770 (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 y)
      (w560912.v470658 (S.res.red (κ := Unit)) (fun U => S.res.w884336 U) S.res.w771813 u) = w530770 y u := by linarith
  refine ⟨(hr.w584887 _).2 (by linarith), hip, ?_⟩
  exact w560912.w749858 _ (fun U => S.res.w884336 U) S.res.w771813 y u hip

end w920300.w379801.w300501
