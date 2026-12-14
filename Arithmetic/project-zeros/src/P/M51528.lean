module
public import P.M58295
public import P.M47483
public import P.M41808
public import P.M10975
public import P.M73124
public import P.M00188
public import P.M26905

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w357961.w080701 w883580.Field w920300.w196431.v556251

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

open Classical in
def w617739 (n : B.T.tow738040.X) (z : M.F) : B.T.tow738040.X :=
  if h : v696127 B.T n.pt.1 then v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 z) else n

variable {B} {n : B.T.tow738040.X}

theorem w076727 (h : v696127 B.T n.pt.1) (z : M.F) :
    w617739 B n z = v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 z) := by
  unfold w617739
  rw [dif_pos h]

theorem w160846 (h : v696127 B.T n.pt.1) (hn : B.v485645.w907786 n = 0) {m : B.T.tow738040.X}
    (hm : B.v485645.w907786 m = 0) : (B.w340776 n.pt.1 h).v485645.w907786 ((v159054 h).symm m) = 0 := by
  have h1 := v556251.w001135 h ((v159054 h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.tow738040.w907786 ((v159054 h).symm m).pt.1 = B.T.tow738040.w907786 m.pt.1 :=
    congrArg B.T.tow738040.w907786 (w994029 h m)
  have h3 : B.T.tow738040.w907786 m.pt.1 = 0 := hm
  have h4 : B.T.tow738040.w907786 n.pt.1 = 0 := hn
  show (B.T.w340776 n.pt.1 h).tow738040.w907786 ((v159054 h).symm m).pt.1 = 0
  linarith

theorem w024085 (h : v696127 B.T n.pt.1) (S : M.Sub Unit) (m : B.T.tow738040.X) :
    (B.w340776 n.pt.1 h).v485645.T.w605439 ((B.w340776 n.pt.1 h).v485645.w199037 S) ((v159054 h).symm m).pt.1 =
      B.v485645.T.w605439 (B.v485645.w199037 S) m.pt.1 - B.v485645.T.w605439 (B.v485645.w199037 S) n.pt.1 := by
  have e := w820763 h (B.w087250 S).1 m.pt.2
  have e2 : ((v159054 h).symm m).pt.1 = m.pt.1 := w994029 h m
  rw [e2]
  exact e

theorem w886239 (v : w877358 (M.Sub Unit)) {k : v.T.tow738040.X} (hk : v.w907786 k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k v887503.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.w453492 y y').2.2.2.2 k v887503.o hk v.w464316
  rw [v.w206923, v.w206923, sub_self, sub_zero] at l
  have w079641 := w560912.w937714 v.w136977 y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k v887503.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.w219048 y'.w219048 * dist k v887503.o := l
    _ ≤ (2 * dist y y') * dist k v887503.o := mul_le_mul_of_nonneg_right w079641 dist_nonneg
    _ = 2 * dist k v887503.o * dist y y' := by ring

theorem w147808 (h : v696127 B.T n.pt.1) (hn : B.v485645.w907786 n = 0) (y : M.F) {m : B.T.tow738040.X}
    (hm : B.v485645.w907786 m = 0) :
    (B.w340776 n.pt.1 h).v485645.b y ((v159054 h).symm m) = B.v485645.b y m - B.v485645.b y n := by
  have hm' := w160846 h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.w340776 n.pt.1 h).v485645.b y ((v159054 h).symm m) = B.v485645.b y m - B.v485645.b y n := by
    intro y hy
    rw [w877358.w832949 _ y hy _ hm', w877358.w832949 _ y hy _ hm,
      w877358.w832949 _ y hy _ hn, ← MeasureTheory.integral_sub
        (w963292.w670270 _ hy hm) (w963292.w670270 _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      w024085 h (y.step β) m)
  have key := Continuous.ext_on w560912.w905942 (w886239 _ hm')
    ((w886239 _ hm).sub (w886239 _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem w192542 (h : v696127 B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 (z.v189190 (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 z))) := by
  have w749115 : v296260 (M.Sub Unit) = 1 := B.v485645.w136977
  have hc : Tendsto (fun k : ℕ => (B.w340776 n.pt.1 h).v485645.v885041 (z.v189190 (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.w340776 n.pt.1 h).v485645.v885041 z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.w340776 n.pt.1 h).v485645.w453492 (z.v189190 (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have w079641 := w560912.w937714 B.v485645.w136977 (z.v189190 (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have w166225 := w560912.w756577 (θ := 0) (hδ k) z
      rw [w749115, Real.sqrt_one, mul_one, dist_comm] at w166225
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((v159054 h).continuous.tendsto _).comp hc

theorem w126430 (h : v696127 B.T n.pt.1) {z : M.F} {a : ℝ} (hz : w032032 z a) :
    v696127 B.T (w617739 B n z).pt.1 := by
  rw [w076727 h]
  obtain ⟨φ, hφ⟩ := w270536.w797574 B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := w519568.w144280 (w192542 h z hδ) fun k =>
    (congrArg (fun p => B.T.v992012 p φ) (w289516 h _)).mpr
      (hφ _ (w032032.w375817 hz (hδ k))
        (w032032.w124723 (w032032.v189190 hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 z)).pt.2, φ, hb⟩

theorem w101591 (h : v696127 B.T n.pt.1) (z : M.F) : B.v485645.w907786 (w617739 B n z) = B.v485645.w907786 n := by
  rw [w076727 h]
  have h0 : (B.T.w340776 n.pt.1 h).tow738040.w907786 ((B.w340776 n.pt.1 h).v485645.v885041 z).pt.1 = 0 :=
    ((B.w340776 n.pt.1 h).v485645.w453492 z z).2.1
  have h1 := v556251.w001135 h ((B.w340776 n.pt.1 h).v485645.v885041 z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.tow738040.w907786 (v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 z)).pt.1 =
      B.T.tow738040.w907786 ((B.w340776 n.pt.1 h).v485645.v885041 z).pt.1 :=
    congrArg B.T.tow738040.w907786 (w289516 h _)
  show B.T.tow738040.w907786 (v159054 h ((B.w340776 n.pt.1 h).v485645.v885041 z)).pt.1 = B.T.tow738040.w907786 n.pt.1
  linarith

end w920300.w196431
