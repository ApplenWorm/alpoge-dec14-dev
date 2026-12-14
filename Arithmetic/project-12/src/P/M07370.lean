module

public import P.M60367
public import P.M17323
public import P.M35449
public import P.M44660
public import P.M07202
public import P.M46456
public import P.M93477

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803 w075803.v232698 w919496

variable {R : w913560}

def w237978 (S : v232698 R) (hn : 0 < R.n) : w370565 R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.w454235 hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (w913560.w058786 _)

structure v999155 (X : w213904) (R : w913560) (τ : Fin 7 → ℝ≥0) where
  S : v818032 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : w536022 R.n → w453644
  w024166 : R.v490046 Z (w923779 R τ)
  E : ∀ p : ℕ × Nat.Primes, w536022 R.n → w131897 → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.w648824 Z E

namespace v999155
variable {X : w213904} {τ : Fin 7 → ℝ≥0} (d : v999155 X R τ)

abbrev T : v232698 R := d.S.tov232698
def s : ℝ := √d.T.κ
def v749107 (y : w300491 v998482) (s t : w036615 R.n → ℝ≥0) : d.T.X := w646030 (w237978 d.T d.hn) d.Z y s t
def v204373 (y : w300491 v998482) : d.T.X := d.v749107 y (fun β => τ β.v153197) 0
def val (x : v995607 (w300491 v998482) R.n) : d.T.w226473 := (d.T.v602423 (d.v749107 x.y x.s x.t)).step (x.β * d.s)
def v970510 (z : w300491 v998482) : Set d.T.w226473 := {U | ∃ V, d.T.v500975 V = U ∧ d.T.v970510 (d.v204373 z) V}
def w899098 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.w226473) : ℝ := d.T.v725453 u (g * d.s) (d.T.v651521 U) (d.T.v651521 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.w374330 p.1)

theorem w540476 : 0 < d.s := Real.sqrt_pos.2 d.T.w664480
include d in
theorem w773319 : w668408 R τ 0 := w430026 fun l => (d.hτ l).1

variable {y z : w300491 v998482} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : w668408 R τ y) : d.T.v319415.Top (P₀ R) (d.v204373 y) :=
  w146458 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy w641762.1 w641762.2

theorem w166027 (hy : w668408 R τ y) {s t : w036615 R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.v153197 = 0) : d.v749107 y s t = d.v749107 0 s t :=
  w005591 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy h

theorem w931863 (hy : w668408 R τ y) (s s' t t' : w036615 R.n → ℝ≥0) :
    d.v749107 y (s + s') (t + t') = d.v749107 y s t ⊞ d.v749107 y s' t' :=
  w745013 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy s s' t t'

theorem w199244 (hy : w668408 R τ y) (ξ : ℝ≥0) (s t : w036615 R.n → ℝ≥0) : d.v749107 y (ξ • s) (ξ • t) = ξ • d.v749107 y s t :=
  w519102 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy ξ s t

theorem w294680 (hy : w668408 R τ y) (s t : w036615 R.n → ℝ≥0) : d.T.D (d.v749107 y s t) = w530770 (d.v749107 y s t) (d.v204373 y) :=
  w363710 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy s t

theorem w497642 (hy : w668408 R τ y) (s t : w036615 R.n → ℝ≥0) : w530770 (d.v749107 y s 0) (d.v749107 y 0 t) = 0 :=
  w539045 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy s t

theorem w617739 (hy : w668408 R τ y) (t : w036615 R.n → ℝ≥0) : d.T.v319415.v977017 (P₀ R) (d.v204373 y) (d.v749107 y 0 t) :=
  w721744 (W := w237978 d.T d.hn) d.hn d.w024166 hy w641762.1 (w641762.2.symm ▸ one_pos) _ _ _ _

theorem w846600 (hy : w668408 R τ y) (s t : w036615 R.n → ℝ≥0) :
    d.T.v035323 (d.v749107 y s t) fun p => d.T.ζ p (v099498 (v163401 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.w884959 (fun α => ⟨_, (w158752 d.w024166 hy).w905906 α⟩) (w454469 d.hat) _

theorem v046139 {x : v995607 (w300491 v998482) R.n} (hy : w668408 R τ x.y) (hx : x.v010796) :
    Continuous fun c => w357961.val ((d.T.v602423 (d.v749107 x.y x.s x.t)).step c) := by
  refine (d.w846600 hy _ _).w984663 (fun e => ?_) ?_
  · have := (w957132 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (w454469 (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem w071996 (x : v995607 (w300491 v998482) R.n) (hy : w668408 R τ x.y) (hx : x.v010796) : d.val x ∈ d.v970510 x.y := by
  have e : d.T.w469344 (d.v749107 x.y x.s x.t) (d.v204373 x.y) = d.T.D (d.v749107 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.w294680 hy _ _).trans_le (d.T.v319415.w908617 _ _ _ w641762.1))
  obtain ⟨V, hV, h⟩ := w056366 _ (d.v046139 hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem w968830 (y : w300491 ℤ) : d.v970510 (fun l => (y l : v998482)) = d.v970510 0 := by
  have e : d.T.v319415.ν (P₀ R) (d.v204373 fun l => (y l : v998482)) = d.T.v319415.ν (P₀ R) (d.v204373 0) :=
    w947605 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 d.T.v563462 w641762.1 w641762.2 y
  simp only [v970510, w597430 e]

theorem v394629 (t : w036615 R.n → ℝ≥0) (U : d.T.w226473) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.v749107 0 0 0 = 0 := (w957132 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 d.w773319).2 ⟨rfl, rfl⟩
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

theorem w315026 (U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (hz : w668408 R τ z) :
    ∀ U₁ ∈ d.v970510 z, ∀ U₂ ∈ d.v970510 z, d.w899098 u g (U₁ ⊔ U₂) U' ≤ d.w899098 u g U₁ U' + d.w899098 u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.w664113.surj U'
  have := h₁.1.w180379 h₂.1 hu (mul_nonneg hg d.w540476.le) V'
  rw [(h₁.v346282 (d.top hz) h₂).2.2, add_zero] at this
  rw [← w620613, d.w747446 hu hg, d.w747446 hu hg, d.w747446 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.w540476.le

theorem w144267 (U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (hz : w668408 R τ z) :
    ∀ U₁ ∈ d.v970510 z, ∀ U₂ ∈ d.v970510 z, d.w899098 u g U' (U₁ ⊓ U₂) ≤ d.w899098 u g U' U₁ + d.w899098 u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.w664113.surj U'
  have := h₁.1.w475666 h₂.1 hu (mul_nonneg hg d.w540476.le) V'
  rw [(h₁.v346282 (d.top hz) h₂).2.2, add_zero] at this
  rw [← w341674, d.w747446 hu hg, d.w747446 hu hg, d.w747446 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.w540476.le

theorem v748064 (s : w036615 R.n → ℝ≥0) (β : ℝ) (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : w668408 R τ z) (e : z 6 = w220534 u)
    (hs : ∀ b, s b = if w036615.v153197 b = 6 then 1 else 0) : d.w899098 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (w723408 (x := d.v749107 z s 0) (x' := d.v749107 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.w540476.le) (w622603 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hz hu hd h2 e hs)
    (d.T.w718080 _).le ?_) d.w540476.le
  rw [w718080, ← sub_mul]
  rfl

theorem w764300 {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.w226473)
    (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f')))
    (hz : w668408 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.v970510 z) (hK : K ∈ d.v970510 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.v153197, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.v153197, γ⟩ ≤ K) :
    (∑ f, (v921748.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.w899098 (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.v749107 z 0 (fun β => ω β.v153197) = d.v749107 0 0 fun β => ω β.v153197 := d.w166027 hz fun _ => .inl zero_le
  have e : (d.v204373 z ⊞ d.v749107 0 0 (fun β => ω β.v153197) : d.T.X) = d.v204373 0 ⊞ d.v749107 0 0 fun β => ω β.v153197 := by
    rw [v204373, v204373, ← d.w931863 d.w773319, ← inv, ← d.w931863 hz]
    exact d.w166027 hz fun β => (hω β.v153197).imp (fun h => by simp [h]) And.right
  have hi₀ := d.w497642 d.w773319 (fun β => τ β.v153197) fun β => ω β.v153197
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

theorem w576820 {x : w689164 (v995607 (w300491 v998482) R.n)} (hx : x.v783589 fun a => w668408 R τ a.y ∧ a.v010796) :
    ∃ V, d.T.v500975 V = x.eval d.val ∧
      d.T.w440246 V fun p => (x.map (v995607.map (v163401 p.1 _))).eval (w616971 (d.T.ζ p) (d.E p) (d.σ p)) := by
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

theorem ex : ∀ᶠ p in R.w113581, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ w369767 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.w641148.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def v663616 : w380013 X R τ where
  𝔏 := d.T.w226473
  val := d.val
  Tight := d.v970510
  w899098 := d.w899098
  val_inv _ _ _ _ hy h := by simp only [val, d.w166027 hy fun β => .inl (h β)]
  corner := d.v394629
  w071996 := d.w071996
  w698216 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.w620613 _ _, (h.v346282 (d.top hz) h').1⟩
  w372948 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.w341674 _ _, (h.v346282 (d.top hz) h').2.1⟩
  w968830 := d.w968830
  w101339 _ _ := d.w101339
  w699220 _ _ := d.w699220
  w315026 _ _ _ := d.w315026
  w144267 _ _ _ := d.w144267
  con _ _ _ := d.v748064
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

theorem w138734 {X : w213904} (h : ∀ R : w913560, 0 < R.n → Nonempty (v818032 X R)) : w291391 X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, w512847⟩ := w208515 R hτ'
  obtain ⟨E, hE⟩ := w913560.w104564 w512847.1 w512847.w519313
  exact ⟨v999155.v663616 ⟨S, hn, hτ', Z, w512847, E, hE⟩⟩

end w357961.w560388
