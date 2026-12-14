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
def w899098 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.w226473) : ℝ :=
    d.T.v725453 u (g * d.s) (d.T.v651521 U) (d.T.v651521 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.w374330 p.1)

theorem w540476 : 0 < d.s :=
  Real.sqrt_pos.2 d.T.w664480

include d in
theorem w773319 : w668408 R τ 0 :=
  w430026 fun l => (d.hτ l).1

variable {y z : w300491 v998482} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : w668408 R τ y) : d.T.v319415.Top (P₀ R) (d.v204373 y) :=
  w146458 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy w641762.1 w641762.2

theorem w166027 (hy : w668408 R τ y) {s t : w036615 R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.v153197 = 0) :
    d.v749107 y s t = d.v749107 0 s t :=
  w005591 d.hn d.hτ d.w024166 hy h

theorem w931863 (hy : w668408 R τ y) (s s' t t' : w036615 R.n → ℝ≥0) :
    d.v749107 y (s + s') (t + t') = d.v749107 y s t ⊞ d.v749107 y s' t' :=
  w745013 d.hn d.hτ d.w024166 hy s s' t t'

theorem w199244 (hy : w668408 R τ y) (ξ : ℝ≥0) (s t : w036615 R.n → ℝ≥0) :
    d.v749107 y (ξ • s) (ξ • t) = ξ • d.v749107 y s t :=
  w519102 d.hn d.hτ d.w024166 hy ξ s t

theorem w294680 (hy : w668408 R τ y) (s t : w036615 R.n → ℝ≥0) :
    d.T.D (d.v749107 y s t) = w530770 (d.v749107 y s t) (d.v204373 y) :=
  w363710 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hy s t

theorem w497642 (hy : w668408 R τ y) (s t : w036615 R.n → ℝ≥0) : w530770 (d.v749107 y s 0) (d.v749107 y 0 t) = 0 :=
  w539045 d.hn d.hτ d.w024166 hy s t

theorem w617739 (hy : w668408 R τ y) (t : w036615 R.n → ℝ≥0) :
    d.T.v319415.v977017 (P₀ R) (d.v204373 y) (d.v749107 y 0 t) :=
  w721744 (W := w237978 d.T d.hn) d.hn d.w024166 hy w641762.1 (w641762.2 ▸ one_pos) _ _ _ _

theorem w846600 (hy : w668408 R τ y) (s t : w036615 R.n → ℝ≥0) :
    d.T.v035323 (d.v749107 y s t) fun p => d.T.ζ p (v099498 (v163401 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.w884959 (fun α => ⟨_, (w158752 d.w024166 hy).w905906 α⟩) (w454469 d.hat) _

theorem v046139 {x : v995607 (w300491 v998482) R.n} (hy : w668408 R τ x.y) (hx : x.v010796) :
    Continuous fun c => w357961.val ((d.T.v602423 (d.v749107 x.y x.s x.t)).step c) :=
  (d.w846600 hy _ _).w984663 ((w957132 d.hn d.hτ d.w024166 hy).not.2 (not_and_or.2 hx)) <|
    (d.S.normal.and (w454469 d.hat).1).mono fun _ h => h.1 _ _ h.2

theorem w071996 (x : v995607 (w300491 v998482) R.n) (hy : w668408 R τ x.y) (hx : x.v010796) :
    d.val x ∈ d.v970510 x.y := by
  have e : d.T.w469344 (d.v749107 x.y x.s x.t) (d.v204373 x.y) = d.T.D _ := (d.top hy _).antisymm <|
    (d.w294680 hy _ _).trans_le (d.T.v319415.w908617 _ _ _ v232698.w641762.1)
  obtain ⟨V, hV, h⟩ := d.T.w056366 _ (d.v046139 hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem w968830 (y : w300491 ℤ) : d.v970510 (fun l => (y l : v998482)) = d.v970510 0 :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => d.T.w597430 <|
    w947605 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 (v232698.v563462 _)
      v232698.w641762.1 v232698.w641762.2 y

theorem v394629 (t : w036615 R.n → ℝ≥0) (U : d.T.w226473) 
    (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  let P := fun t => U ≤ (d.T.v602423 (d.v749107 0 0 t)).step 0
  have hz : P 0 := by
    have h0 : d.v749107 0 0 0 = 0 := (w957132 d.hn d.hτ d.w024166 d.w773319).2 ⟨rfl, rfl⟩
    show U ≤ _
    rw [h0, d.T.w626664.v665726, w560912.w767154]; simp
  have e : t = ∑ β, t β • Pi.single β 1 := by ext; simp [Pi.single_apply]
  show U ≤ (d.T.v602423 (d.v749107 0 0 t)).step (0 * d.s)
  rw [zero_mul, e]
  refine Finset.sum_induction _ P (fun a b ha hb => ?_) hz fun β _ => ?_
  · have := d.w931863 d.w773319 0 0 a b
    rw [add_zero] at this
    show U ≤ _
    rw [this, d.T.w626664.box, ← add_zero (0 : ℝ)]
    exact (le_inf ha hb).trans (w560912.w486757 _ _ _ _)
  rcases eq_or_ne (t β) 0 with h0 | h0
  · rwa [h0, zero_smul]
  have := d.w199244 d.w773319 (t β) 0 (Pi.single β 1)
  rw [smul_zero] at this
  show U ≤ _
  rw [this, d.T.w626664.smul, w560912.w927538 h0, zero_div]
  simpa [val] using h β

theorem w747446 (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (V V' : d.T.w599178) :
    d.w899098 u g (d.T.v500975 V) (d.T.v500975 V') = d.T.v725453 u (g * d.s) V V' / d.s := by
  rw [w899098, d.T.w698972 hu (mul_nonneg hg d.w540476.le) (d.T.w718080 _) (d.T.w718080 _)]

theorem w101339 (U U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) :
    d.w899098 u g U U' ≤ (v921748.fin u).depth R * g * rel U U' := by
  have h := d.T.w417895 hu (mul_nonneg hg d.w540476.le) (d.T.v651521 U) (d.T.v651521 U')
  rw [d.T.w718080, d.T.w718080] at h
  rw [w899098, div_le_iff₀ d.w540476]
  exact h.trans_eq (by ring)

theorem w699220 (U U' w070701 : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) :
    d.w899098 u g U w070701 ≤ d.w899098 u g U U' + d.w899098 u g U' w070701 := by
  rw [w899098, w899098, w899098, ← add_div]
  exact div_le_div_of_nonneg_right (d.T.w770105 hu (mul_nonneg hg d.w540476.le) ..) d.w540476.le

theorem w315026 (U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (hz : w668408 R τ z) :
    ∀ U₁ ∈ d.v970510 z, ∀ U₂ ∈ d.v970510 z,
      d.w899098 u g (U₁ ⊔ U₂) U' ≤ d.w899098 u g U₁ U' + d.w899098 u g U₂ U' := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.w718080 U', ← d.T.w620613, d.w747446 hu hg, d.w747446 hu hg, d.w747446 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.w540476.le
  simpa [(h.v346282 (d.top hz) h').2.2] using h.1.w180379 h'.1 hu (mul_nonneg hg d.w540476.le) _

theorem w144267 (U' : d.T.w226473) (hu : (v921748.fin u).v364617 R) (hg : 0 ≤ g) (hz : w668408 R τ z) :
    ∀ U₁ ∈ d.v970510 z, ∀ U₂ ∈ d.v970510 z,
      d.w899098 u g U' (U₁ ⊓ U₂) ≤ d.w899098 u g U' U₁ + d.w899098 u g U' U₂ := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.w718080 U', ← d.T.w341674, d.w747446 hu hg, d.w747446 hu hg, d.w747446 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.w540476.le
  simpa [(h.v346282 (d.top hz) h').2.2] using h.1.w475666 h'.1 hu (mul_nonneg hg d.w540476.le) _

theorem v748064 (s : w036615 R.n → ℝ≥0) (β : ℝ) (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R)
    (h2 : 2 * (v921748.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : w668408 R τ z) (e : z 6 = w220534 u)
    (hs : ∀ b, s b = if w036615.v153197 b = 6 then 1 else 0) :
    d.w899098 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (d.T.w723408 hu (mul_nonneg hg d.w540476.le)
    (w622603 (W := w237978 d.T d.hn) d.hn d.hτ d.w024166 hz hu hd h2 e hs) (d.T.w718080 _).le
    (by rw [d.T.w718080, val, sub_mul]; rfl)) d.w540476.le

theorem w764300 {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ)
    (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.w226473)
    (hu : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f')))
    (hz : w668408 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0)
    (hU : U ∈ d.v970510 z) (hK : K ∈ d.v970510 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.v153197, 0⟩)
    (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.v153197, γ⟩ ≤ K) :
    (∑ f, (v921748.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.w899098 (u f) (g f) U K := by
  obtain ⟨⟨V, rfl, hV⟩, ⟨V', rfl, hV'⟩⟩ := And.intro hU hK
  have i : ∀ s t, (∀ β, s β ≤ t β ∨ z β.v153197 = 0) → d.v749107 z s t = d.v749107 0 s t :=
    fun _ _ => d.w166027 hz
  have i0 := i 0 (fun β => ω β.v153197) fun _ => .inl bot_le
  have := d.T.w764300 (c₀ := 0 * d.s) (c₁ := γ * d.s) (g := fun f => g f * d.s)
    (d.top d.w773319) ((d.w294680 d.w773319 _ _).trans ((w757738 _ _).trans (d.w497642 d.w773319 _ _)))
    (d.w497642 d.w773319 _ _).ge (d.w617739 d.w773319 _) (i0 ▸ d.w617739 hz _)
    ((congrArg (d.v204373 z ⊞ ·) i0).symm.trans ((d.w931863 hz _ 0 0 _).symm.trans ((i _ _ fun β => by
      simpa using (hω β.v153197).imp (·.ge) (·.2)).trans (d.w931863 d.w773319 _ _ _ _))))
    hV hV' lo hi (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.w540476.le⟩) hd
  rw [Finset.sum_congr rfl fun f _ => d.w747446 (hu f).1 (hu f).2 V V', ← Finset.sum_div,
    le_div_iff₀ d.w540476]
  convert this using 1
  simp only [← mul_assoc, ← Finset.sum_mul]; ring

theorem w118687 :
    Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.w113581 (𝓝 d.s) := by
  have := ((d.T.w590038.comp R.w150986).sqrt)
  refine this.congr fun p => ?_
  simp [σ, Real.sqrt_div', Real.sqrt_sq (Nat.cast_nonneg _)]

theorem w576820 {x : w689164 (v995607 (w300491 v998482) R.n)} (hx : x.v783589 fun a => w668408 R τ a.y ∧ a.v010796) :
    ∃ V, d.T.v500975 V = x.eval d.val ∧
      d.T.w440246 V fun p =>
        (x.map (v995607.map (v163401 p.1 _))).eval (w616971 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨T, e, hT⟩ := d.w071996 a hx.1 hx.2
    exact ⟨T, e, (d.w846600 hx.1 a.s a.t).w160327 (d.v046139 hx.1 hx.2).continuousAt hT.1 e
      ((d.w118687.const_mul a.β).congr fun _ => (mul_div_assoc ..).symm)⟩
  | sup _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊔ V', by rw [d.T.w620613, e, e']; rfl, h.v479243 h'⟩
  | inf _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊓ V', by rw [d.T.w341674, e, e']; rfl, h.v467638 h'⟩

theorem w378891 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.w113581 atTop :=
  tendsto_natCast_atTop_atTop.comp (d.T.w838450.comp (R.w150986.mono_right R.hU))

theorem w641148 : Tendsto d.σ R.w113581 atTop :=
  (d.w118687.pos_mul_atTop (Real.sqrt_pos.2 d.T.w664480) d.w378891).congr' <|
    (d.w378891.eventually_gt_atTop 0).mono fun _ h => div_mul_cancel₀ _ h.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.w113581, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have w513829 : ∀ᶠ p in R.w113581, 1 ≤ R.J p.1 :=
    (R.w513829.comp (R.w150986.mono_right R.hU)).eventually_ge_atTop 1
  filter_upwards [d.w378891.eventually_ge_atTop (max (|C| * (d.s + 1)) 1), w513829,
    R.w450365.comap _,
    R.w150986.eventually (d.T.w084376.filter_mono R.hU),
    d.w118687.eventually (gt_mem_nhds (lt_add_one d.s))] with p h0 w513829 hp hl hσ
  have l1 : 1 ≤ (d.T.lam p.1 : ℝ) := le_of_max_le_right h0
  have w904517 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  have hs : d.σ p ≤ (d.s + 1) * d.T.lam p.1 := (div_le_iff₀ (by linarith)).1 hσ.le
  calc (C * d.σ p) ^ 3 ≤ (|C| * d.σ p) ^ 3 :=
        (le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_nonneg w904517])
    _ ≤ ((d.T.lam p.1 : ℝ) * d.T.lam p.1) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) w904517)
        ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_max_le_left h0) (by positivity))) 3
    _ ≤ (d.T.lam p.1 : ℝ) ^ 20 := by
      rw [← pow_two, ← pow_mul]; exact pow_le_pow_right₀ l1 (by norm_num)
    _ ≤ (R.J p.1 ^ (20⁻¹ : ℝ)) ^ 20 := by rw [← one_div]; gcongr
    _ = R.J p.1 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    _ ≤ R.J p.1 ^ 10 := le_self_pow₀ w513829 (by norm_num)
    _ ≤ _ := (R.w164950 hp w513829).2.1

theorem ex :
    ∀ᶠ p in R.w113581, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
      w369767 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1,
    R.w150986.eventually (d.T.w590038.eventually (lt_mem_nhds d.T.w664480)),
    d.w378891.eventually_gt_atTop 0] with p h e k l
  rw [σ, Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity)).1 k).le]
  exact ⟨h, e⟩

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

theorem w138734 {X : w213904} (h : ∀ R : w913560, 0 < R.n → Nonempty (v818032 X R)) :
    w291391 X := by
  intro R τ hn hτ
  have hτ' l : 0 < τ l ∧ τ l < 2 := ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, w512847⟩ := w208515 R hτ'
  obtain ⟨E, hE⟩ := R.w104564 w512847.1 w512847.w519313
  exact ⟨(v999155.mk (h R hn).some hn hτ' Z w512847 E hE).v663616⟩

end w357961.w560388
