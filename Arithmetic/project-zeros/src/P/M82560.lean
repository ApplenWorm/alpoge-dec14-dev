module

public import P.M48294
public import P.M18967

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

def w108910 : Set B.T.tow738040.X := {m | B.v485645.w907786 m = 0}

def w779828 : Set B.T.tow738040.X := {n | B.v485645.w907786 n = 0 ∧ v696127 B.T n.pt.1}

variable {B}

namespace w503668

theorem w160846 {n : B.T.tow738040.X} (h : v696127 B.T n.pt.1) (hn : B.v485645.w907786 n = 0)
    {m : B.T.tow738040.X} (hm : B.v485645.w907786 m = 0) :
    (B.w340776 n.pt.1 h).v485645.w907786 ((v159054 h).symm m) = 0 := by
  have h1 := v556251.w001135 h ((v159054 h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.tow738040.w907786 ((v159054 h).symm m).pt.1 = B.T.tow738040.w907786 m.pt.1 :=
    congrArg B.T.tow738040.w907786 (w994029 h m)
  have h3 : B.T.tow738040.w907786 m.pt.1 = 0 := hm
  have h4 : B.T.tow738040.w907786 n.pt.1 = 0 := hn
  show (B.T.w340776 n.pt.1 h).tow738040.w907786 ((v159054 h).symm m).pt.1 = 0
  linarith

theorem w544300 {n : B.T.tow738040.X} (h : v696127 B.T n.pt.1) : v159054 h v887503.o = n :=
  v887503.ext (Subtype.ext (w052752 h))

theorem w222284 {z : M.F} (hz : w106374 z) : z.w219048 = z := by
  unfold w560912.w219048
  rw [show z.v463997 = 0 from hz, neg_zero, w560912.w352774]

theorem w705112 {X : Type*} [MetricSpace X] [v767560 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    v767560.w281695 x y t = p := by
  have hc := v767560.w773463 x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (v767560.w281695 x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem w331193 {n : B.T.tow738040.X} (h : v696127 B.T n.pt.1) (x : (B.T.w340776 n.pt.1 h).tow738040.X) :
    dist (v159054 h x) n = dist x v887503.o := by
  have l := (v159054 h).dist_eq x v887503.o
  rwa [w544300 h] at l

end w503668

theorem w732028 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) : w617739 B n 0 = n := by
  rw [w076727 hn.2, w877358.w016002]
  exact w503668.w544300 hn.2

theorem w434525 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) {z z' : M.F} (hz : w106374 z)
    (hz' : w106374 z') : dist (w617739 B n z) (w617739 B n z') ≤ dist z z' := by
  rw [w076727 hn.2, w076727 hn.2]
  refine ((v159054 hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.w340776 n.pt.1 hn.2).v485645.w453492 z z').1
  rw [w503668.w222284 hz, w503668.w222284 hz'] at l
  exact l

theorem w496618 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) {z : M.F} (hz : w106374 z) :
    dist (w617739 B n z) n = w225675 z := by
  rw [w076727 hn.2]
  exact (w503668.w331193 hn.2 _).trans
    (((B.w340776 n.pt.1 hn.2).v485645.w128974 z).trans (by rw [w503668.w222284 hz]))

theorem w784276 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) {y z : M.F} (hy : w106374 y)
    (hz : w106374 z) : B.v485645.b y n + w530770 y z ≤ B.v485645.b y (w617739 B n z) := by
  have hm : B.v485645.w907786 (w617739 B n z) = 0 := (w101591 hn.2 z).trans hn.1
  have e1 := w147808 hn.2 hn.1 y hm
  have w694113 : (v159054 hn.2).symm (w617739 B n z) = (B.w340776 n.pt.1 hn.2).v485645.v885041 z := by
    rw [w076727 hn.2]
    exact (v159054 hn.2).symm_apply_apply _
  rw [w694113] at e1
  have e2 := ((B.w340776 n.pt.1 hn.2).v485645.w429547 y z).1
  rw [w503668.w222284 hy, w503668.w222284 hz] at e2
  linarith

theorem w901834 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) {m : B.T.tow738040.X}
    (hm : m ∈ w108910 B) {y : M.F} (hy : w106374 y) :
    dist m (w617739 B n y) ^ 2 ≤ dist m n ^ 2 + w225675 y ^ 2 - 2 * (B.v485645.b y m - B.v485645.b y n) := by
  have hm0 : B.v485645.w907786 m = 0 := hm
  have hm' := w503668.w160846 hn.2 hn.1 hm0
  have e1 := w147808 hn.2 hn.1 y hm0
  have e2 := ((B.w340776 n.pt.1 hn.2).v485645.w429547 y y).2 _ hm'
  rw [w503668.w222284 hy, e1] at e2
  have d1 : dist m (w617739 B n y) = dist ((v159054 hn.2).symm m) ((B.w340776 n.pt.1 hn.2).v485645.v885041 y) := by
    rw [w076727 hn.2]
    calc dist m (v159054 hn.2 ((B.w340776 n.pt.1 hn.2).v485645.v885041 y))
        = dist (v159054 hn.2 ((v159054 hn.2).symm m)) (v159054 hn.2 ((B.w340776 n.pt.1 hn.2).v485645.v885041 y)) := by
          rw [(v159054 hn.2).apply_symm_apply]
      _ = _ := (v159054 hn.2).dist_eq _ _
  have d2 : dist m n = dist ((v159054 hn.2).symm m) v887503.o := by
    have l := w503668.w331193 hn.2 ((v159054 hn.2).symm m)
    rwa [(v159054 hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem w772735 {m m' : B.T.tow738040.X} (hm : m ∈ w108910 B) (hm' : m' ∈ w108910 B)
    {y y' : M.F} (hy : w106374 y) (hy' : w106374 y') :
    |(B.v485645.b y m - B.v485645.b y' m) - (B.v485645.b y m' - B.v485645.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.v485645.w453492 y y').2.2.2.2 m m' hm hm'
  rwa [w503668.w222284 hy, w503668.w222284 hy'] at l

theorem w045717 {m : B.T.tow738040.X} (hm : m ∈ w108910 B) : B.v485645.b 0 m = 0 := by
  have l := B.v485645.w110835 0 0 0 m
  rw [w560912.w352774, w903466.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem w048446 {m : B.T.tow738040.X} (hm : m ∈ w108910 B) (ξ : ℝ≥0) {y : M.F}
    (hy : w106374 y) : B.v485645.b (ξ • y) m = ξ * B.v485645.b y m := by
  have l := B.v485645.w110835 ξ 0 y m
  rwa [w560912.w352774] at l

theorem w589116 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) {y z : M.F} (hy : w106374 y)
    (hz : w106374 z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.v485645.b y (w617739 B n (s.toNNReal • z)) := by
  have w815496 : v767560.w375085 (fun ξ : ℝ≥0 => w617739 B n (ξ • z)) (w225675 z.w219048) := by
    intro s t
    show dist (w617739 B n (s • z)) (w617739 B n (t • z)) = _
    rw [w076727 hn.2, w076727 hn.2]
    exact ((v159054 hn.2).dist_eq _ _).trans (((B.w340776 n.pt.1 hn.2).v485645.w453492 z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have w936455 : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have w167635 : w617739 B n (((1 - b) • s + b • s').toNNReal • z) =
      v767560.w281695 (w617739 B n (s.toNNReal • z)) (w617739 B n (s'.toNNReal • z)) b := by
    symm
    apply w503668.w705112 hb1
    · have r1 := w815496 (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := w815496 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ w936455,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := w815496 (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := w815496 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ w936455,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.v485645.b y (w617739 B n (s.toNNReal • z)) + b • B.v485645.b y (w617739 B n (s'.toNNReal • z)) ≤
    B.v485645.b y (w617739 B n (((1 - b) • s + b • s').toNNReal • z))
  rw [w167635, smul_eq_mul, smul_eq_mul]
  exact B.v485645.w144505 y _ _ b hb1

variable (B)

def v640539.w435195 : w907395 (M.Sub Unit) B.T.tow738040.X where
  Z := w108910 B
  w053045 := w779828 B
  R := w617739 B
  b := B.v485645.b
  w270493 := fun _ hn => hn.1
  w107474 := fun n hn z _ => by
    show B.v485645.w907786 (w617739 B n z) = 0
    rw [w101591 hn.2]
    exact hn.1
  w964012 := fun n hn z _ a ha => ⟨by
    show B.v485645.w907786 (w617739 B n z) = 0
    rw [w101591 hn.2]
    exact hn.1, w126430 hn.2 ha⟩
  w779143 := fun _ hn => w732028 hn
  w450948 := fun _ hn _ _ hz hz' => w434525 hn hz hz'
  w786820 := fun _ hn _ hn' z _ => w525905 hn.2 hn'.2 hn.1 hn'.1 z
  w399060 := fun _ hn _ hz => w496618 hn hz
  w263376 := fun _ hn _ _ hy hz => w784276 hn hy hz
  cmp := fun _ hn _ hm _ hy => w901834 hn hm hy
  w200129 := fun _ hm _ hm' _ _ hy hy' => w772735 hm hm' hy hy'
  w384365 := fun _ hm => w045717 hm
  w110835 := fun _ hm ξ _ hy => w048446 hm ξ hy
  w034263 := fun _ hn _ _ hy hz => w589116 hn hy hz

end w920300.w196431
