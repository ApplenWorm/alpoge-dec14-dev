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
  have le : ∀ {x x' : w142571 N}, Q x → Q x' → ∀ ϑ, f (w911996.v908891 x x' ϑ) ≤ ϑ + f (w911996.v908891 x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have w573381 := w962907 hx' hx (-ϑ)
      have raise := h.raise _ ϑ w573381
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨w573381.1, w573381.2⟩ (w962907 hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [w911996.v908891, w911996.w232864]
      · rintro (_ | _) (_ | _) <;> simp [w911996.v908891, w911996.w232864]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]

variable (f x x') in
def w938749 (ϑ : ℝ) : ℝ := (f (w911996.v908891 x x' ϑ) - ϑ) + (f (w911996.v908891 x' x ϑ) - ϑ)

theorem w982221 : w938749 f x x' = w938749 f x' x := funext fun _ => add_comm _ _

theorem w180577 (h : v602443 Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (v257026 N)} (hg : w663204 g) :
    w938749 f (x.move g) (x'.move g) = w938749 f x x' := by
  have e : ∀ {x x' : w142571 N}, Q x → Q x' → ∀ ϑ, f (w911996.v908891 (x.move g) (x'.move g) ϑ) = f (w911996.v908891 x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (w962907 hx hx' ϑ) hg]
      simp only [w911996.v908891, w911996.w809305, apply_ite (w142571.move g)]
  funext ϑ
  rw [w938749, e hx hx', e hx' hx, w938749]

theorem w567787 (h : v602443 Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.w892331 I) (hI' : x'.w892331 I)
    {w : w142571 N} (hw : Q w) (hw' : w.w892331 I') (hd : Disjoint I I') : w938749 f (x.add w) (x'.add w) = w938749 f x x' := by
  have e : ∀ {x x' : w142571 N}, Q x → Q x' → x.w892331 I → x'.w892331 I → ∀ ϑ,
      f (w911996.v908891 (x.add w) (x'.add w) ϑ) = f (w911996.v908891 x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (w962907 hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [w911996.v908891, w911996.w809305, apply_ite fun y : w142571 N => y.add w]
  funext ϑ
  rw [w938749, e hx hx' hI hI', e hx' hx hI' hI, w938749]

variable [DecidableEq N]

theorem w888895 (R : w733841 Q f) (h : v602443 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) : v887503.w282760 n n' ϑ = f (w911996.v908891 x x' ϑ) - ϑ := by
  have shift : (w529494.shift ϑ n'.pt).1 = R.T.w857491 (-ϑ) n'.pt.1 := by
    rw [R.T.w056433, neg_neg]
    rfl
  have idx := v556251.w629995 n.pt.2 (n.pt ⊓ w529494.shift ϑ n'.pt).2
  rw [v556251.v498322, Sublattice.coe_inf, R.T.w961613, R.T.w644840 inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.w000566 hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl

theorem w894707 (R : w733841 Q f) (h : v602443 Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X} (hn : n.pt.1 = R.U x)
    (hn' : n'.pt.1 = R.U x') : w938749 f x x' = fun ϑ => v887503.w282760 n n' ϑ + v887503.w282760 n' n ϑ :=
  funext fun ϑ => by rw [w888895 R h hx hx' hn hn', w888895 R h hx' hx hn' hn, w938749]
end w206550

section w568436
variable {L : Type*} [Lattice L] [w529494 L] (F G : v887503 L)
theorem w916921 (r : ℝ) : 0 ≤ v887503.w282760 F G r := w919496.w858848 _ _
theorem w581343 : Antitone (v887503.w282760 F G) := fun _ _ h => w919496.w895721 _ (G.w728060 h)
theorem w551067 : dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (v887503.w282760 F G r + v887503.w282760 G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (w916921 F G r) (w916921 G F r)))
end w568436

section Cube
variable {q : ℕ} {I : Finset v642603} {x : Bool → w142571 v642603}

variable (x) in
def w778835 (A : Finset (Fin q)) (s : Fin q → Bool) : w142571 v642603 := w142571.v078602 A fun i => (x (s i)).v003468 i

variable (I) in
def v208223 (A : Finset (Fin q)) : Finset v642603 := A.biUnion fun i => I.image (v642603.v602423 i)

private theorem w192546 {i j : Fin q} (h : i ≠ j) : Disjoint (I.image (v642603.v602423 i)) (I.image (v642603.v602423 j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (v642603.w613597 e).1).symm

theorem w698737 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (v642603.v602423 i)) (v208223 I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => w192546 fun e => h (e ▸ hj)

theorem w891476 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    w778835 x (insert i A) s = ((x (s i)).v003468 i).add (w778835 x A s) := w142571.v801870 A i _

theorem w298557 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    w778835 x A (Function.update s i b) = w778835 x A s := by
  have e : ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).v003468 j t = (x (s j)).v003468 j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [w778835, w142571.v078602, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]

variable (hx : ∀ b, (x b).w892331 I)
include hx

theorem w041733 (A : Finset (Fin q)) (s : Fin q → Bool) : (w778835 x A s).w892331 (v208223 I A) :=
  w142571.w534032 A _ _ (fun _ _ => (hx _).v003468 _) fun _ _ _ _ => w192546

variable {f : w473935 v642603} (h : v602443 w142571.v818032 f)
include h

theorem w418443 (c : ℕ) (b : Bool) : w938749 f ((x b).v003468 c) ((x !b).v003468 c) = w938749 f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := w828516 c I
  rw [hg _ (hx _), hg _ (hx _), w180577 h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [w982221, rfl]

theorem w511042 (s : Fin q → Bool) (i : Fin q) :
    w938749 f (w778835 x Finset.univ s) (w778835 x Finset.univ (Function.update s i !s i)) = w938749 f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), w891476, w891476, w298557 out, Function.update_self,
    w567787 h ⟨_, (hx _).v003468 _⟩ ⟨_, (hx _).v003468 _⟩ ((hx _).v003468 _) ((hx _).v003468 _) ⟨_, w041733 hx _ s⟩
      (w041733 hx _ s) (w698737 out), w418443 hx h]
end Cube

section Zero
variable (Z : v359527) {x x' : w142571 v642603}

theorem w773961 (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) :
    Z.J (w911996.v908891 x x' ϑ) = ϑ + w480239 (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law : w560912.w663959 (Z.F x) (Z.F x') = w010032 p q r :=
    w560912.w562734 _ _ fun a b => (w697792 p q r a b).trans (h a b).symm
  rw [Z.rep.w845403 w982588 Z.model hx hx', law, w318093]
  rw [w560912.w375710, law, w030556]

theorem w773848 (hx : x.v818032) (hx' : x'.v818032) :
    w938749 Z.J x x' = fun ϑ => 2 * w480239 (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [w938749, w773961 Z hx hx', w773961 Z hx' hx, dist_comm (Z.F x')]
  ring

theorem w948057 {I I' : Finset v642603} {y y' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I) (hy : y.w892331 I')
    (hy' : y'.w892331 I') (hd : Disjoint I I') : dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  have step : ∀ {A : Finset v642603} {z : w142571 v642603}, z.w892331 A → ∀ a,
      v747052.v968609 (w127576 w142571.v818032 Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact w322504.Indep.w274476 (Z.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.w499633 w982588 Z.model ⟨I, hx⟩).1.trans
      (Z.rep.w499633 w982588 Z.model ⟨I, hx'⟩).1.symm)

theorem w392116 (hx : x.v818032) (hx' : x'.v818032) : IntegrableOn (w938749 Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, w938749 Z.J x x' ϑ := Z.rep.v758105 w982588 Z.model hx hx'

theorem w311407 {q : ℕ} {I : Finset v642603} {x : Bool → w142571 v642603} (hx : ∀ b, (x b).w892331 I) (A : Finset (Fin q))
    (s : Fin q → Bool) : dist (Z.F (w778835 x A s)) (Z.F (w778835 x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [w778835, w142571.v022271]
  | insert i A hi ih =>
    rw [w891476, w891476, w948057 Z ((hx _).v003468 _) ((hx _).v003468 _) (w041733 hx _ _) (w041733 hx _ _)
      (w698737 hi), ih, (w392116 Z ⟨_, (hx _).v003468 _⟩ ⟨_, (hx _).v003468 _⟩).2,
      w418443 hx Z.model.w727006, ← (w392116 Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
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
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.w071617.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)

theorem w943823 (hx : x.v818032) (hx' : x'.v818032) (ϑ : ℝ) : w938749 Z.J x x' ϑ - 2 ≤ w938749 (Z.Δ ℓ) x x' ϑ := by
  have one : ∀ {x x' : w142571 v642603}, x.v818032 → x'.v818032 → Z.J (w911996.v908891 x x' ϑ) - Z.Δ ℓ (w911996.v908891 x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (w909660 Z hℓ (w962907 hx hx' ϑ) fun _ _ => w613016).trans (Real.log_le_log two_pos two)
  rw [w938749, w938749]
  linarith [one hx hx', one hx' hx]

variable (R : w733841 w142571.v818032 (Z.Δ ℓ))
include R

theorem w321341 : ∃ n : {x : w142571 v642603 // x.v818032} → R.T.X, ∀ x x', IntegrableOn (w938749 (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (w938749 (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ w938749 (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, w938749 (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.w025881 hℓ
  choose n hn _ using fun x : {x : w142571 v642603 // x.v818032} => R.w828406 w982588 Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [w894707 R hf.w727006 x.2 x'.2 (hn x) (hn x')]
  exact ⟨(v887503.w119537 _ _).add (v887503.w119537 _ _), (w581343 _ _).add (w581343 _ _),
    fun _ => add_nonneg (w916921 _ _ _) (w916921 _ _ _), w551067 _ _⟩

theorem w857061 {I : Finset v642603} {x : Bool → w142571 v642603} (hx : ∀ b, (x b).w892331 I) :
    ∫ ϑ in Ioi 0, w938749 Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, w938749 (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := w321341 Z hℓ R
  have plus : ∀ b, (x b).v818032 := fun b => ⟨I, hx b⟩
  refine w137442 (w392116 Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let y : (Fin (k ^ 2) → Bool) → {x : w142571 v642603 // x.v818032} :=
    fun s => ⟨w778835 x Finset.univ s, _, w041733 hx _ s⟩
  have diag : ∀ s, 2 * ((k : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, w938749 Z.J (x true) (x false) t) - 2 * k * ξ) ≤
      dist (n (y s)) (n (y fun i => !s i)) ^ 2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist : dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k * dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), w311407 Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (w803171 ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact w773848 Z (plus _) (plus _) ▸ (w636473 _).const_mul 2
    · refine le_of_eq_of_le ?_ (w943823 Z hℓ (y s).2 (y _).2 _)
      simp only [w773848 Z (plus _) (plus _), w773848 Z (y _).2 (y _).2, dist, w402488 pos.le]
      ring
  have edge : ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i))) ^ 2 =
      2 * ∫ ϑ in Ioi 0, w938749 (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, w511042 hx (Z.model.w071617.w727006 ℓ hℓ)]
  have w778835 := (Finset.sum_le_sum fun s _ => diag s).trans (w265641 (k ^ 2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at w778835
  linarith [le_of_mul_le_mul_left w778835 (Nat.cast_pos.2 Fintype.card_pos)]

theorem w487620 (hx : x.v818032) (hx' : x'.v818032) {ϑ : ℝ} (w370961 : 0 ≤ ϑ) :
    Z.Δ ℓ (w911996.v908891 x x' ϑ) = Z.J (w911996.v908891 x x' ϑ) := by
  have le : ∀ {x x' : w142571 v642603}, x.v818032 → x'.v818032 → ∀ ϑ, Z.Δ ℓ (w911996.v908891 x x' ϑ) ≤ Z.J (w911996.v908891 x x' ϑ) :=
    fun hx hx' ϑ => Z.model.w071617.le ℓ hℓ _ (w962907 hx hx' ϑ)
  obtain ⟨I, hI⟩ := w142571.w181075 (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := w321341 Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := w028362 int (w392116 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (w857061 Z hℓ R hI) anti (w773848 Z hx hx' ▸ (w636473 _).const_mul 2) w370961
  rw [w938749, w938749] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime

end w357961.w083745
