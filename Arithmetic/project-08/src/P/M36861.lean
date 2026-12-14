module

public import P.M66229
public import P.M63347
public import P.M22662

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w700974
open w913560

variable {A : v746865} {d : v622112 A} {R : w913560} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, w745122 (p := P) (A.res P) R.n} {κ : ℝ}

theorem w578634 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := w508728.eventually h

theorem w595602 :
    ∀ᶠ p in R.w113581, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.w245861]
  filter_upwards [R.w450365, R.w887457.eventually (w578634 (eventually_ge_atTop 1))] with p h w513829 _
  exact ⟨(R.w164950 h w513829).2.1, (R.w164950 h w513829).2.2.1⟩

theorem w437051 : ∀ᶠ p in R.w113581, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [w595602, R.w150986.eventually (w578634 (eventually_ge_atTop 1))] with p h w513829
  exact (le_self_pow₀ w513829 (by norm_num)).trans h.1

theorem w348734 (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.w113581,
    w216828 (ζ (R.J p.1) p.2) (w927159 (R.J p.1) (Λ (R.J p.1))) (w394330 (R.J p.1) (Λ (R.J p.1))) (w682037 b (R.J p.1)) := by
  filter_upwards [w595602, R.w150986.eventually (w578634 hT)] with p w247121 h
  obtain ⟨𝒥, hζ, -⟩ := h.w515110
  have := w345776 (𝒥 p.2 w247121.1 w247121.2) (w682037 b (R.J p.1)) (w684300 h.w865349)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans w894491⟩
  rwa [← (hζ p.2 w247121.1 w247121.2).2] at this

theorem w033371 (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → v066965 J * (R.n * w927159 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (w682037 b J : ℝ) ^ 2 / P ≤
      ε * (w682037 b J : ℝ) ^ 2 := by
  have small := (w442390.mul (hκ.const_mul (R.n : ℝ))).add ((w790793 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le w513829 P hP
  have lam := w606152 (b := b) h.w865349
  have ht := h.w865349
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (w513829.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem w112409 (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (w713276 : α ≠ γ)
    (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.w113581,
      w151421 (ζ (R.J p.1) p.2) (w927159 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (w682037 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := w544203 w713276 a ha k
  filter_upwards [w595602, w437051, R.w150986.eventually (w578634 (hT.and ((w033371 hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p w247121 hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.w515110
  have main := hc p.2 _ _ _ (𝒥 p.2 w247121.1 w247121.2) (w682037 b (R.J p.1)) (hζ _ _ _).1 (w684300 h.w865349).1
    (w684300 h.w865349).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans w894491⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 w247121.1 w247121.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem w763269 {z : ℕ → ℝ} (hz : R.w300071 z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, w369767 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.w113581, (v780494 fun ω => ∃ α, E p α ω ≠ (w080701.v339805 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E w405995 hE using fun p : ℕ × Nat.Primes => w651118 (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, w405995, ?_⟩
  have power : ∀ᶠ p in R.w113581, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.w195082 p.1) :=
    w016296.w553156 (R := { R with n := R.n + 1 })
  filter_upwards [power, w595602, R.w150986.eventually (hz.1.and (hz.v479103.and
    (w578634 (eventually_ge_atTop 2))))] with p hp w247121 ⟨low, h₀, w513829⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans w247121.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem w203927 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (w513829 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (w682037 b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (w402079.comp w513829).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, w513829.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le w894491 (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem w615111 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem w757521 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [w615111 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : w453644} {y : ℕ → A.M.F} {w757149 : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem w196189 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (w861984 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (w861984 i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem w445740 (hA : d.w339979 c) (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J)) (hz : R.w300071 z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (w757149 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.w152852 (y i) ∧ w904492.w327685 (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (w080701.v339805 (z i) 0) (y i) (w757149 i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := w196189 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.w152852 x.1 ∧ w904492.w327685 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (w080701.v339805 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .v665726, w904492.w327685.v665726.v558824 (Nat.zero_le _)⟩) (by
    filter_upwards [w578634 hT, hz.1, high, hz.v479103, w578634 (eventually_ge_atTop 0),
      w578634 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ w513829 hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [w195082, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.w865349])).trans low
    obtain ⟨y, w757149, err, hy⟩ := h.w119324 hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le w513829)) (w080701.w355114 w513829 h₀ 0)
    exact ⟨(y, w757149, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem v050269 (hc : 0 ≤ c) (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.w300071 z) (h : ∀ᶠ i in (R.U : Filter ℕ), w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (w757149 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.v115716 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.w508728).mul hz.v840176
  have w194281 := (((w790793 (2 + b + C)).const_mul 2).add
    ((w790793 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.w508728
  have both := main.add w194281
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 3), w578634 (eventually_gt_atTop 0)]
    with i hi ht w513829 T
  refine (hi.height T).trans ?_
  have lam := w606152 (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (w682037 b (R.J i) : ℝ)
  have w433116 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl w433116).trans_eq ?_
  field_simp
  ring

theorem w442916 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (w757149 i) (err i))
    (w316019 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n)} (w405995 : ∀ p, w369767 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.w113581, (v780494 fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.w420401 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.w113581]
      fun p => (w682037 b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((w402079.comp R.w508728).pow 3).const_mul 2
  have good : ∀ᶠ p in R.w113581, (p.2 : ℕ) ∉ w757149 p.1 :=
    R.w245861.2 ((R.w746752 w757149 _ share (h.mono fun i hi => hi.w057403)).mono fun _ hp _ => hp)
  refine w203927 (R.w508728.comp R.w150986) ?_
  filter_upwards [good, hat, w595602, R.w077154 err (h.mono fun i hi => hi.w354834) w316019,
    R.w150986.eventually (h.and (w578634 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((w839528 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat w247121 small ⟨sum, ht, range, w513829⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 w247121.1 w247121.2 good _ (w405995 p) hat).trans (w757521 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.w354834 p.2
        gcongr
    _ = 1 := by field_simp

theorem v768555 (hA : d.w339979 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.w300071 z) (j : Fin R.n) :
    ∃ (L : w453644) (y : ℕ → A.M.F) (E : _), R.v322820 L z ∧ w668408 d R (fun i => w682037 b (R.J i)) y ∧
      w973788 R.U (fun i => d.D (y i) / ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.v115716 z ∧
      R.w648824 (fun _ : Unit => L) E ∧
      (fun p => dist (A.w420401 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.w113581]
        fun p => (w682037 b (R.J p.1) : ℝ) := by
  have w865349 := w578634 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, w757149, err, fin, sum⟩ := w445740 hA hT hz j
  obtain ⟨g, lim, bound⟩ := v050269 hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.v115716 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (w682037 b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [w865349, w578634 (eventually_gt_atTop 0)] with i ht w513829
    exact mul_pos (pow_pos (one_pos.trans_le (w606152 ht)) 2) w513829
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have w734357 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.w285291 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have w316019 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, w865349, w578634 (eventually_ge_atTop K), w578634 (eventually_ge_atTop 1),
      w578634 (w839528 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ w513829 lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (w682037 b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (w133139 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.w285291 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ w513829 (by norm_num)
  obtain ⟨E, w405995, hat⟩ := w763269 hz
  refine ⟨fun i => w080701.v339805 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (w329950 R.U w734357) lim height, ⟨.of_forall w405995, ?_⟩,
    w442916 hb sum w316019 w405995 hat⟩
  · exact w866993 (fun i => w373917 _) hz
      (w939843.mono' (.of_forall fun _ => w859181 _ _) (hz.v479103.mono fun _ => w801650))
  · refine .of_bound' ?_
    filter_upwards [w865349, w578634 (w839528 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine w203927 R.w508728 ?_
    filter_upwards [sum, w865349] with i hi ht
    linarith [hi.mean, w615111 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [w734357, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine w016296.w945152 (isBigO_refl _ _) (fun _ => w016296.w814336 _) ?_
    filter_upwards [hat, R.w150986.eventually (w578634 (eventually_ge_atTop 1))] with p hp w513829
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ w513829) (by norm_num))
end Lift

end w357961.w075803.w700974
