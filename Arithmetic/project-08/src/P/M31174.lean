import P.M99558
import P.M61670
import P.M07370

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080 v818032 w237978)

namespace w389748
open w357961.w560388 hiding w668408 v995607 w036615 w536022 v099498 wt v163401 w380013 v999155 w646030 v599993 w923779 w616971 o097893 w654877 w300491 w291391 w664789
open w075803.v232698 w919496

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : w913560} {a b c : ℕ → ℕ}

structure w991835 (R : w913560) (τ : ι → ℝ≥0) (W : w370565 R a b c) (Z : w536022 dep → w453644) : Prop where
  w024166 : R.v490046 Z (w489906 dep R τ)
  w158752 : ∀ y, v732368 R τ y → R.v490046 (v099498 dep y Z) (w489906 dep R τ)
  w454469 : ∀ y E, R.w648824 Z E → R.w648824 (v099498 dep y Z) fun p => v099498 dep (w783352 p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  w745013 : ∀ y, v732368 R τ y → ∀ s s' t t',
    w699512 dep W Z y (s + s') (t + t') = w699512 dep W Z y s t ⊞ w699512 dep W Z y s' t'
  w519102 : ∀ y, v732368 R τ y → ∀ (ξ : ℝ≥0) s t, w699512 dep W Z y (ξ • s) (ξ • t) = ξ • w699512 dep W Z y s t
  w957132 : ∀ y, v732368 R τ y → ∀ s t, w699512 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  w005591 : ∀ y, v732368 R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (w036615.v153197 β) = 0) → w699512 dep W Z y s t = w699512 dep W Z 0 s t
  w363710 : ∀ y, v732368 R τ y → ∀ s t, W.D (w699512 dep W Z y s t) = w530770 (w699512 dep W Z y s t) (w560752 dep W τ Z y)
  w539045 : ∀ y, v732368 R τ y → ∀ s t, w530770 (w699512 dep W Z y s 0) (w699512 dep W Z y 0 t) = 0
  w146458 : ∀ y, v732368 R τ y → ∀ 𝔭 : v921748, 𝔭.v364617 R → 𝔭.depth R = 1 → W.tow678855.Top 𝔭 (w560752 dep W τ Z y)
  w721744 : ∀ y, v732368 R τ y → ∀ 𝔭 : v921748, 𝔭.v364617 R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.tow678855.v977017 𝔭 (w699512 dep W Z y s t) (w699512 dep W Z y s' t')
  w622603 : ∀ y, v732368 R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (v921748.fin u).v364617 R → 0 < (v921748.fin u).depth R →
    2 * (v921748.fin u).depth R < τ l → y l = w220534 u → ∀ s : w036615 dep → ℝ≥0, (∀ β, s β = if w036615.v153197 β = l then 1 else 0) →
    W.ν (.fin u) (w699512 dep W Z y s 0) = W.ν (.fin u) (w699512 dep W Z 0 s 0)
  w977634 : W.tow678855.w816080 → ∀ u : ℕ → ℕ, (v921748.inf u).v364617 R → (v921748.inf u).depth R = 1 → ∀ y, w428059 R y →
    W.ν (.inf u) (w560752 dep W τ Z y) = W.ν (.inf u) (w560752 dep W τ Z 0)
end Frames

def w167966 : Prop :=
  ∀ (R : w913560) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : w536022 dep → w453644, ∀ {a b c : ℕ → ℕ} (W : w370565 R a b c), w991835 dep R τ W Z

section w178017
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : w913560}

structure v999155 (X : w213904) (R : w913560) (τ : ι → ℝ≥0) where
  S : v818032 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : w536022 dep → w453644
  w676138 : w991835 dep R τ (w237978 S.tov232698 hn) Z
  E : ∀ p : ℕ × Nat.Primes, w536022 dep → w080701.w131897 → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.w648824 Z E

namespace v999155
variable {dep} {X : w213904} {τ : ι → ℝ≥0} (d : v999155 dep X R τ)

abbrev T : v232698 R := d.S.tov232698
def s : ℝ := √d.T.κ
def v749107 (y : ι → v998482) (s t : w036615 dep → ℝ≥0) : d.T.X := w699512 dep (w237978 d.T d.hn) d.Z y s t
def v204373 (y : ι → v998482) : d.T.X := d.v749107 y (fun β => τ (w036615.v153197 β)) 0
def val (x : v995607 dep (ι → v998482)) : d.T.w226473 := (d.T.v602423 (d.v749107 x.y x.s x.t)).step (x.β * d.s)
def v970510 (z : ι → v998482) : Set d.T.w226473 := {U | ∃ V, d.T.v500975 V = U ∧ d.T.v970510 (d.v204373 z) V}
def w899098 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.w226473) : ℝ := d.T.v725453 u (g * d.s) (d.T.v651521 U) (d.T.v651521 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.w374330 p.1)

theorem w540476 : 0 < d.s := Real.sqrt_pos.2 d.T.w664480

include d in
theorem w003031 {y : ι → v998482} (hy : w428059 R y) : v732368 R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem w773319 : v732368 R τ 0 := by
  refine fun l => ⟨w913560.w058786 _, ?_⟩
  have := (w913560.v999886 (R := R) (w357961.w560388.w646996.w627428 (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → v998482} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : v732368 R τ y) : d.T.v319415.Top (P₀ R) (d.v204373 y) :=
  d.w676138.w146458 y hy _ w641762.1 w641762.2

theorem w166027 (hy : v732368 R τ y) {s t : w036615 dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (w036615.v153197 β) = 0) :
    d.v749107 y s t = d.v749107 0 s t :=
  d.w676138.w005591 y hy s t h

theorem w931863 (hy : v732368 R τ y) (s s' t t' : w036615 dep → ℝ≥0) :
    d.v749107 y (s + s') (t + t') = d.v749107 y s t ⊞ d.v749107 y s' t' :=
  d.w676138.w745013 y hy s s' t t'

theorem w199244 (hy : v732368 R τ y) (ξ : ℝ≥0) (s t : w036615 dep → ℝ≥0) : d.v749107 y (ξ • s) (ξ • t) = ξ • d.v749107 y s t :=
  d.w676138.w519102 y hy ξ s t

theorem w294680 (hy : v732368 R τ y) (s t : w036615 dep → ℝ≥0) : d.T.D (d.v749107 y s t) = w530770 (d.v749107 y s t) (d.v204373 y) :=
  d.w676138.w363710 y hy s t

theorem w497642 (hy : v732368 R τ y) (s t : w036615 dep → ℝ≥0) : w530770 (d.v749107 y s 0) (d.v749107 y 0 t) = 0 :=
  d.w676138.w539045 y hy s t

theorem w617739 (hy : v732368 R τ y) (t : w036615 dep → ℝ≥0) : d.T.v319415.v977017 (P₀ R) (d.v204373 y) (d.v749107 y 0 t) :=
  d.w676138.w721744 y hy _ w641762.1 (w641762.2.symm ▸ one_pos) _ _ _ _

theorem w846600 (hy : v732368 R τ y) (s t : w036615 dep → ℝ≥0) :
    d.T.v035323 (d.v749107 y s t) fun p => d.T.ζ p (v099498 dep (w783352 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.w884959 (fun α => ⟨_, (d.w676138.w158752 y hy).w905906 α⟩) (d.w676138.w454469 y _ d.hat) _

theorem v046139 {x : v995607 dep (ι → v998482)} (hy : v732368 R τ x.y) (hx : x.v010796) :
    Continuous fun c => w357961.val ((d.T.v602423 (d.v749107 x.y x.s x.t)).step c) := by
  refine (d.w846600 hy _ _).w984663 (fun e => ?_) ?_
  · have := (d.w676138.w957132 x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.w676138.w454469 x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem w071996 (x : v995607 dep (ι → v998482)) (hy : v732368 R τ x.y) (hx : x.v010796) : d.val x ∈ d.v970510 x.y := by
  have e : d.T.w469344 (d.v749107 x.y x.s x.t) (d.v204373 x.y) = d.T.D (d.v749107 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.w294680 hy _ _).trans_le (d.T.v319415.w908617 _ _ _ w641762.1))
  obtain ⟨V, hV, h⟩ := w056366 _ (d.v046139 hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem w997409 (x : v995607 dep (ι → v998482)) (hy : w428059 R x.y) (hx : x.v010796) : d.val x ∈ d.v970510 0 := by
  have e : d.T.v319415.ν (P₀ R) (d.v204373 x.y) = d.T.v319415.ν (P₀ R) (d.v204373 0) :=
    d.w676138.w977634 d.T.v563462 _ w641762.1 w641762.2 x.y hy
  have h := d.w071996 x (d.w003031 hy) hx
  simpa only [v970510, w597430 e] using h

theorem v394629 (t : w036615 dep → ℝ≥0) (U : d.T.w226473) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.v749107 0 0 0 = 0 := (d.w676138.w957132 0 d.w773319 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, w626664.v665726, w560912.w767154, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.w931863 d.w773319 0 0 f g
    rw [add_zero] at this
    rw [this, w626664.box]
    simpa using (le_inf hf hg).trans (w560912.w486757 _ _ 0 0)
  | single β ξ =>
    have := d.w199244 d.w773319 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, w626664.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [w903466.zero_smul', w560912.w767154, ite_eq_left le_rfl]
      exact le_top
    · rw [w560912.w927538 hξ, zero_div]
      exact h β

theorem w747446 (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (V V' : d.T.w599178) :
    d.w899098 u g (d.T.v500975 V) (d.T.v500975 V') = d.T.v725453 u (g * d.s) V V' / d.s := by
  rw [w899098, w698972 hu (mul_nonneg hg d.w540476.le) (d.T.w718080 _) (d.T.w718080 _)]

theorem w101339 (U U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) :
    d.w899098 u g U U' ≤ (v921748.fin u).depth R * g * rel U U' := by
  have := w417895 hu (mul_nonneg hg d.w540476.le) (d.T.v651521 U) (d.T.v651521 U')
  rw [w718080, w718080] at this
  rw [w899098, div_le_iff₀ d.w540476]
  linarith

theorem w699220 (U U' w070701 : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) :
    d.w899098 u g U w070701 ≤ d.w899098 u g U U' + d.w899098 u g U' w070701 := by
  rw [w899098, w899098, w899098, ← add_div]
  exact div_le_div_of_nonneg_right (w770105 hu (mul_nonneg hg d.w540476.le) _ _ _) d.w540476.le

theorem w315026 (U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (hz : v732368 R τ z) :
    ∀ U₁ ∈ d.v970510 z, ∀ U₂ ∈ d.v970510 z, d.w899098 u g (U₁ ⊔ U₂) U' ≤ d.w899098 u g U₁ U' + d.w899098 u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.w664113.surj U'
  have := h₁.1.w180379 h₂.1 hu (mul_nonneg hg d.w540476.le) V'
  rw [(h₁.v346282 (d.top hz) h₂).2.2, add_zero] at this
  rw [← w620613, d.w747446 hu hg, d.w747446 hu hg, d.w747446 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.w540476.le

theorem w144267 (U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (hz : v732368 R τ z) :
    ∀ U₁ ∈ d.v970510 z, ∀ U₂ ∈ d.v970510 z, d.w899098 u g U' (U₁ ⊓ U₂) ≤ d.w899098 u g U' U₁ + d.w899098 u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.w664113.surj U'
  have := h₁.1.w475666 h₂.1 hu (mul_nonneg hg d.w540476.le) V'
  rw [(h₁.v346282 (d.top hz) h₂).2.2, add_zero] at this
  rw [← w341674, d.w747446 hu hg, d.w747446 hu hg, d.w747446 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.w540476.le

theorem v748064 (s : w036615 dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (v921748.fin u).v364617 R)
    (hd : 0 < (v921748.fin u).depth R) (h2 : 2 * (v921748.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : v732368 R τ z)
    (e : z l = w220534 u) (hs : ∀ b, s b = if w036615.v153197 b = l then 1 else 0) :
    d.w899098 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (w723408 (x := d.v749107 z s 0) (x' := d.v749107 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.w540476.le) (d.w676138.w622603 z hz u l hl hu hd h2 e s hs)
    (d.T.w718080 _).le ?_) d.w540476.le
  rw [w718080, ← sub_mul]
  rfl

theorem w764300 {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.w226473)
    (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f')))
    (hz : v732368 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.v970510 z) (hK : K ∈ d.v970510 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (w036615.v153197 β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (w036615.v153197 β), γ⟩ ≤ K) :
    (∑ f, (v921748.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.w899098 (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.v749107 z 0 (fun β => ω (w036615.v153197 β)) = d.v749107 0 0 fun β => ω (w036615.v153197 β) := d.w166027 hz fun _ => .inl zero_le
  have e : (d.v204373 z ⊞ d.v749107 0 0 (fun β => ω (w036615.v153197 β)) : d.T.X) = d.v204373 0 ⊞ d.v749107 0 0 fun β => ω (w036615.v153197 β) := by
    rw [v204373, v204373, ← d.w931863 d.w773319, ← inv, ← d.w931863 hz]
    exact d.w166027 hz fun β => (hω (w036615.v153197 β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.w497642 d.w773319 (fun β => τ (w036615.v153197 β)) fun β => ω (w036615.v153197 β)
  have h := v232698.w764300 (d.top d.w773319) ((d.w294680 d.w773319 _ _).trans ((w593988.w044525 _ _).trans hi₀)) hi₀.ge
    (d.w617739 d.w773319 _) (inv ▸ d.w617739 hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.w540476.le⟩) hd
  simp only [fun f => d.w747446 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.w540476]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem w118687 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.w113581 (𝓝 d.s) := by
  refine (d.T.w590038.sqrt.comp R.w150986).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem w576820 {x : w689164 (v995607 dep (ι → v998482))} (hx : x.v783589 fun a => v732368 R τ a.y ∧ a.v010796) :
    ∃ V, d.T.v500975 V = x.eval d.val ∧
      d.T.w440246 V fun p => (x.map (v995607.map (w783352 p.1 _))).eval (w616971 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.w071996 a hx.1 hx.2
    refine ⟨V, hV, (d.w846600 hx.1 a.s a.t).w160327 (d.v046139 hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.w118687.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [w620613, hV, hV']; rfl, h.v479243 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [w341674, hV, hV']; rfl, h.v467638 h'⟩

theorem w378891 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.w113581 atTop :=
  d.T.w378891.comp R.w150986

theorem w641148 : Tendsto d.σ R.w113581 atTop := by
  refine (d.w118687.pos_mul_atTop d.w540476 d.w378891).congr' ?_
  filter_upwards [d.w378891.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.w113581, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have w247121 : ∀ᶠ p in R.w113581, (p.2 : ℕ) ∈ R.w247121 p.1 := R.w245861.2 (R.w450365.mono fun _ h _ => h)
  filter_upwards [d.w118687.eventually_le_const (lt_add_one _), w247121, d.w378891.eventually_ge_atTop 1,
    d.w378891.eventually_ge_atTop (|C| * (d.s + 1)), R.w150986.eventually d.T.w427555,
    R.w150986.eventually (w913560.w508728.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.w164950 h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.w113581, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    w080701.w369767 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.w641148.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def w076097 : w671627 dep X R τ where
  𝔏 := d.T.w226473
  val := d.val
  Tight := d.v970510
  w899098 := d.w899098
  val_inv _ _ _ _ hy h := by simp only [val, d.w166027 hy fun β => .inl (h β)]
  corner := d.v394629
  w071996 := d.w071996
  w997409 := d.w997409
  w698216 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.w620613 _ _, (h.v346282 (d.top hz) h').1⟩
  w372948 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.w341674 _ _, (h.v346282 (d.top hz) h').2.1⟩
  w101339 _ _ := d.w101339
  w699220 _ _ := d.w699220
  w315026 _ _ _ := d.w315026
  w144267 _ _ _ := d.w144267
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.v748064 s β l hl hu hd h2 hg hz e hs
  w764300 u g _ ω γ U K hu hd hz hω _ _ := d.w764300 u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  w641148 := d.w641148
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.w576820 hx
    obtain ⟨V', hV', h'⟩ := d.w576820 hx'
    exact hV ▸ hV' ▸ h.w670453 h'

end v999155
end w178017

theorem w503690 (hF : w167966) (X : w213904) : w207276 X := by
  intro h R ι _ _ dep τ hι w578199 hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (w578199 l).1.trans_le (w578199 l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, w512847⟩ := hF R dep τ hn w578199 hτ
  have F := w512847 (w237978 S.tov232698 hn)
  obtain ⟨E, hE⟩ := w913560.w104564 F.w024166.1 F.w024166.w519313
  exact ⟨v999155.w076097 ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end w389748

theorem w500129 : w389748.w167966 := by
  intro R ι _ _ dep τ hn w578199 hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (w578199 l).2
  obtain ⟨Z, w512847⟩ := w208515 dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { w024166 := w512847
      w158752 := fun y hy => w158752 w512847 hy
      w454469 := fun y E hE => w454469 hE
      w745013 := fun y hy s s' t t' => w745013 hn hd hτ w512847 hy s s' t t'
      w519102 := fun y hy ξ s t => w519102 hn hd hτ w512847 hy ξ s t
      w957132 := fun y hy s t => w957132 hn hd hτ w512847 hy
      w005591 := fun y hy s t h => w005591 hn hd hτ w512847 hy h
      w363710 := fun y hy s t => w363710 hn hd hτ w512847 hy s t
      w539045 := fun y hy s t => w539045 hn hd hτ w512847 hy s t
      w146458 := fun y hy 𝔭 w233979 w350140 => w146458 hn hd hτ w512847 hy w233979 w350140
      w721744 := fun y hy 𝔭 w233979 w350140 s s' t t' => w721744 hn hd w512847 hy w233979 w350140 s s' t t'
      w622603 := fun y hy u l hl hu hdu h2 e s hs => w622603 hn hd hτ w512847 hy hl hu hdu h2 e hs
      w977634 := fun hs u hu hdu y hy => w977634 hn hd hτ w512847 hs hu hdu hy }

theorem w344001 (X : w213904) : w207276 X := w389748.w503690 w500129 X

end w439130.G
