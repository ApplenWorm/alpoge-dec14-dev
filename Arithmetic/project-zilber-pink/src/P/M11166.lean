module

public import P.M02596
public import P.M04161
import P.M00392

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace w357961.w083745
open w903466 v767560
set_option warn.classDefReducibility false

section w206550
variable {N : Type} [w855532 N] {Q : w142571 N → Prop} {f : w473935 N} {x x' : w142571 N}

theorem w962907 (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (w911996.v908891 x x' ϑ).v225906 Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem w728233 (h : v602443 Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (w911996.v908891 x x' ϑ) = ϑ + f (w911996.v908891 x' x (-ϑ)) := by
  have r := h.raise (w911996.v908891 x' x (-ϑ)) ϑ (w962907 hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := w962907 hx' hx (-ϑ)
  have v' := w962907 hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [w911996.v908891, w911996.w232864]
    | intro i j; cases i <;> cases j <;> simp [w911996.v908891, w911996.w232864]
variable (f x x') in
def w938749 (ϑ : ℝ) : ℝ := (f (w911996.v908891 x x' ϑ) - ϑ) + (f (w911996.v908891 x' x ϑ) - ϑ)

private theorem w727730 (φ : w142571 N → w142571 N) (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).w809305 φ = w911996.v908891 (φ x) (φ x') ϑ := by
  unfold w911996.w809305 w911996.v908891
  congr 1
  funext b
  cases b <;> rfl

theorem w982221 : w938749 f x x' = w938749 f x' x :=
  funext fun _ => add_comm _ _
theorem w180577 (h : v602443 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (v257026 N)}
    (hg : w663204 g) : w938749 f (x.move g) (x'.move g) = w938749 f x x' := by
  funext ϑ
  simp only [w938749, ← h.move _ g (w962907 hx hx' ϑ) hg, ← h.move _ g (w962907 hx' hx ϑ) hg,
    w727730]
theorem w567787 (h : v602443 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.w892331 I)
    (hI' : x'.w892331 I) {w : w142571 N} (hw : Q w) (hw' : w.w892331 I') (hd : Disjoint I I') :
    w938749 f (x.add w) (x'.add w) = w938749 f x x' := by
  funext ϑ
  simp only [w938749, ← h.context _ I I' w (w962907 hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (w962907 hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    w727730]
variable [DecidableEq N]

theorem w888895 (R : w733841 Q f) (h : v602443 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    v887503.w282760 n n' ϑ = f (w911996.v908891 x x' ϑ) - ϑ := by
  have p : R.T.w857491 (-ϑ) (R.U x') = (w529494.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.w056433, neg_neg]
    try rfl
  rw [← R.w000566 hx hx' h, ← hn, p, w738040.w903916,
    ENNReal.toReal_ofReal (w919496.w858848 _ _)]
  rfl
theorem w894707 (R : w733841 Q f) (h : v602443 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    w938749 f x x' = fun ϑ => v887503.w282760 n n' ϑ + v887503.w282760 n' n ϑ := by
  funext ϑ
  simp only [w938749, w888895 R h hx hx' hn hn', w888895 R h hx' hx hn' hn]
end w206550

section w568436
variable {L : Type*} [Lattice L] [w529494 L] (F G : v887503 L)
theorem w916921 (r : ℝ) : 0 ≤ v887503.w282760 F G r := w919496.w858848 _ _
theorem w581343 : Antitone (v887503.w282760 F G) :=
  fun _ _ hr => w919496.w895721 _ (G.w728060 hr)
theorem w551067 :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (v887503.w282760 F G r + v887503.w282760 G F r) := by
  rw [v887503.w299754, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (w916921 F G r) (w916921 G F r)))]
end w568436

section Cube
variable {q : ℕ} {I : Finset v642603} {x : Bool → w142571 v642603}

variable (x) in
def w778835 (A : Finset (Fin q)) (s : Fin q → Bool) : w142571 v642603 :=
  w142571.v078602 A fun i => (x (s i)).v003468 i

variable (I) in
def v208223 (A : Finset (Fin q)) : Finset v642603 := A.biUnion fun i => I.image (v642603.v602423 i)

private theorem w192546 {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (v642603.v602423 i)) (I.image (v642603.v602423 j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (v642603.w613597 e).1.symm)
theorem w698737 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (v642603.v602423 i)) (v208223 I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => w192546 (j := j) fun e => h (e ▸ hj)
theorem w891476 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    w778835 x (insert i A) s = ((x (s i)).v003468 i).add (w778835 x A s) :=
  w142571.v801870 A i _
theorem w298557 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    w778835 x A (Function.update s i b) = w778835 x A s := by
  unfold w778835 w142571.v078602
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).v003468 j t = (x (s j)).v003468 j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).w892331 I)
include hx

theorem w041733 (A : Finset (Fin q)) (s : Fin q → Bool) : (w778835 x A s).w892331 (v208223 I A) :=
  w142571.w534032 A _ _ (fun i _ => (hx _).v003468 i) fun _ _ _ _ => w192546
variable {f : w473935 v642603} (h : v602443 w142571.v818032 f)
include h

theorem w418443 (c : ℕ) (b : Bool) :
    w938749 f ((x b).v003468 c) ((x !b).v003468 c) = w938749 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := w828516 c I
  rw [hg _ (hx b), hg _ (hx !b), w180577 h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [w982221, rfl]
theorem w511042 (s : Fin q → Bool) (i : Fin q) :
    w938749 f (w778835 x Finset.univ s) (w778835 x Finset.univ (Function.update s i !s i)) =
      w938749 f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), w891476, w891476, Function.update_self,
    w298557 hi, w567787 h ⟨_, (hx _).v003468 i⟩ ⟨_, (hx _).v003468 i⟩ ((hx _).v003468 i)
      ((hx _).v003468 i) ⟨_, w041733 hx _ s⟩ (w041733 hx _ s) (w698737 hi)]
  exact w418443 hx h i (s i)
end Cube

section Zero
variable (Z : v359527) {x x' : w142571 v642603}

theorem w773961 (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) :
    Z.J (w911996.v908891 x x' ϑ) = ϑ + w480239 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : w560912.w663959 (Z.F x) (Z.F x') = w010032 p q r :=
    w560912.w547726 fun a b => by rw [w560912.w076839, w697792, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [w560912.w375710, law, w030556]
  rw [Z.rep.w845403 w982588 Z.model hx hx' ϑ, law, w318093 hd]
theorem w773848 (hx : x.v818032) (hx' : x'.v818032) :
    w938749 Z.J x x' = fun ϑ => 2 * w480239 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [w938749, w773961 Z hx hx', w773961 Z hx' hx, dist_comm]
  ring
theorem w948057 {I I' : Finset v642603} {y y' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I)
    (hy : y.w892331 I') (hy' : y'.w892331 I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact w322504.Indep.w274476 (Z.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.w499633 w982588 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.w499633 w982588 Z.model ⟨I, hx'⟩).1.symm)
theorem w392116 (hx : x.v818032) (hx' : x'.v818032) : IntegrableOn (w938749 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, w938749 Z.J x x' ϑ :=
  Z.rep.v758105 w982588 Z.model hx hx'
theorem w311407 {q : ℕ} {I : Finset v642603} {x : Bool → w142571 v642603} (hx : ∀ b, (x b).w892331 I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (w778835 x A s)) (Z.F (w778835 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [w778835, w142571.v022271]
  | insert i A hi ih =>
    simp only [w891476]
    rw [w948057 Z ((hx (s i)).v003468 i) ((hx !s i).v003468 i) (w041733 hx A s)
      (w041733 hx A _) (w698737 hi), ih,
      (w392116 Z ⟨_, (hx (s i)).v003468 i⟩ ⟨_, (hx !s i).v003468 i⟩).2,
      w418443 hx Z.model.w727006 i (s i), ← (w392116 Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : v359527) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : w142571 v642603}
include hℓ

theorem w909660 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 v642603 ρ κ}
    (hs : s.v225906 w142571.v818032) {C : ℝ} (hC : ∀ sh w, w492976 s.v sh w → w082968 s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.w071617.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem w943823 (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) :
    w938749 Z.J x x' ϑ - 2 ≤ w938749 (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : w142571 v642603) (hy : y.v818032) (hy' : y'.v818032) =>
    w909660 Z hℓ (w962907 hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have w536605 := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at w536605
      simpa [w082968, w911996.v908891, Fintype.sum_bool, Finset.univ_unique] using w536605
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have w000584 : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [w938749]
  nlinarith
variable (R : w733841 w142571.v818032 (Z.Δ ℓ))
include R

theorem w321341 : ∃ n : {x : w142571 v642603 // x.v818032} → R.T.X, ∀ x x',
    IntegrableOn (w938749 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (w938749 (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ w938749 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, w938749 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt w167635 using fun y : {x : w142571 v642603 // x.v818032} =>
    R.w828406 w982588 Z.model (Z.model.w025881 hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [w894707 R (Z.model.w071617.w727006 ℓ hℓ) y.2 y'.2 (w167635 y).1 (w167635 y').1]
  exact ⟨(v887503.w119537 _ _).add (v887503.w119537 _ _),
    (w581343 _ _).add (w581343 _ _), fun _ => add_nonneg (w916921 _ _ _)
      (w916921 _ _ _), w551067 _ _⟩
theorem w857061 {I : Finset v642603} {x : Bool → w142571 v642603} (hx : ∀ b, (x b).w892331 I) :
    ∫ ϑ in Ioi 0, w938749 Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, w938749 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨w715738, w557215⟩ := w321341 Z hℓ R
  have plus : ∀ b, (x b).v818032 := fun b => ⟨I, hx b⟩
  have cont : Continuous (w938749 Z.J (x true) (x false)) := by
    rw [w773848 Z (plus true) (plus false)]
    exact continuous_const.mul (w636473 _)
  refine w137442 (w392116 Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have w951349 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (w778835 x Finset.univ s).v818032 :=
    fun s => ⟨_, w041733 hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, w938749 Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (w715738 ⟨_, pc s⟩) (w715738 ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := w557215 ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have w685942 : dist (Z.F (w778835 x Finset.univ s)) (Z.F (w778835 x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg w951349.le dist_nonneg)).1 (by
        rw [w311407 Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := w803171 cont int nn w951349 hξ fun t => by
      have g := w943823 Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [w773848 Z (pc _) (pc _), w685942, w402488 w951349.le] at g
      simp only [w773848 Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((v767560.w265641 _ fun s => w715738 ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(w557215 ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, w511042 hx (Z.model.w071617.w727006 ℓ hℓ)]))
  simp at key
  nlinarith
theorem w487620 (hx : x.v818032) (hx' : x'.v818032) {ϑ : ℝ} (w370961 : 0 ≤ ϑ) :
    Z.Δ ℓ (w911996.v908891 x x' ϑ) = Z.J (w911996.v908891 x x' ϑ) := by
  obtain ⟨I, hI⟩ := w142571.w181075 (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨w715738, w557215⟩ := w321341 Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.w071617.le ℓ hℓ _ (w962907 hx hx' t))
    (Z.model.w071617.le ℓ hℓ _ (w962907 hx' hx t))
  have e := w028362 (w557215 ⟨x, hx⟩ ⟨x', hx'⟩).1 (w392116 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (w857061 Z hℓ R hI) (w557215 ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [w773848 Z hx hx']
      exact continuous_const.mul (w636473 _)) w370961
  have := le ϑ
  simp only [w938749] at e
  linarith [this.1, this.2]
end Prime

end w357961.w083745
