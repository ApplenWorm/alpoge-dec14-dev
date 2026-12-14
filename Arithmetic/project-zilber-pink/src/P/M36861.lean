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

theorem w578634 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) :=
    R.hU (R.w513829.eventually h)

private theorem w124660 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ p in R.w113581, q (R.J p.1) :=
  R.w150986.eventually (w578634 h)

theorem w595602 :
    ∀ᶠ p in R.w113581, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  filter_upwards [w124660 (R := R) (eventually_ge_atTop 1), (R.w245861 (q :=
      fun p => (p.2 : ℕ) ∈ R.w247121 p.1)).2 (R.w450365.mono fun _ hp _ => hp)]
    with p h1 hw
  exact ⟨(R.w164950 hw h1).2.1, (R.w164950 hw h1).2.2.1⟩

theorem w437051 : ∀ᶠ p in R.w113581, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [w124660 (R := R) (eventually_ge_atTop 1), w595602] with p h1 hw
  exact (le_self_pow₀ h1 (by norm_num)).trans hw.1

theorem w348734 (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.w113581,
    w216828 (ζ (R.J p.1) p.2) (w927159 (R.J p.1) (Λ (R.J p.1))) (w394330 (R.J p.1) (Λ (R.J p.1))) (w682037 b
        (R.J p.1)) := by
  filter_upwards [w124660 hT, w595602] with p hT hw
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  rw [(hζ p.2 hw.1 hw.2).2]
  refine w345776 _ _ (w684300 ht) fun x hx => ⟨(mem x hx).1, (mem x hx).2.trans ?_⟩
  simpa using w894491

theorem w033371 (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0
        < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → v066965 J * (R.n * w927159 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (w682037 b J : ℝ) ^ 2 / P ≤
      ε * (w682037 b J : ℝ) ^ 2 := by
  have first : Tendsto (fun J => v066965 J * R.n * (w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2)) atTop (𝓝 0) :=
      by
    simpa using (w442390.mul_const (R.n : ℝ)).mul hκ
  have second : Tendsto (fun J : ℝ => 9 * |c| * (Real.log J ^ 4 / J)) atTop (𝓝 0) := by
    simpa using (w790793 4).const_mul (9 * |c|)
  filter_upwards [hT, first.eventually_lt_const (half_pos hε),
      second.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with J hT h1 h2 w513829 P hP
  have ht := hT.w865349
  have w667311 : (0 : ℝ) < (w682037 b J : ℝ) ^ 2 := by
    have := w606152 (b := b) ht
    positivity
  have h3 : ((Λ J).card + 1 : ℝ) ≤ 3 * Real.log J ^ 2 := by nlinarith [hT.card]
  have card : ((Λ J).card + 1 : ℝ) ^ 2 ≤ 9 * Real.log J ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  have A : v066965 J * (R.n * w927159 J (Λ J)) ≤ ε / 2 * (w682037 b J : ℝ) ^ 2 := by
    have e : v066965 J * (R.n * w927159 J (Λ J)) = v066965 J * R.n * (w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) *
        (w682037 b J : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1.le w667311.le
  have B : c * ((Λ J).card + 1) ^ 2 * (w682037 b J : ℝ) ^ 2 / P ≤ ε / 2 * (w682037 b J : ℝ) ^ 2 := by
    calc c * ((Λ J).card + 1) ^ 2 * (w682037 b J : ℝ) ^ 2 / P
        ≤ |c| * (9 * Real.log J ^ 4) * (w682037 b J : ℝ) ^ 2 / J := by
          refine div_le_div₀ (by positivity) ?_ w513829 hP
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self c) card (by positivity)
              (abs_nonneg c)) w667311.le
      _ = 9 * |c| * (Real.log J ^ 4 / J) * (w682037 b J : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 * (w682037 b J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2.le w667311.le
  linarith

theorem w112409 (hT : ∀ᶠ J in atTop, w556548 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n →
        ℝ≥0} (k : ℕ) {ε : ℝ} (w713276 : α ≠ γ)
    (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.w113581,
      w151421 (ζ (R.J p.1) p.2) (w927159 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (w682037 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := w544203 w713276 a ha k
  filter_upwards [w124660 hT, w595602, w437051, w124660 (w033371 hT hκ c hε),
    w124660 (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ))] with p hT hw hJP w032394 hk
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  have hP : 2 * k + 8 ≤ (p.2 : ℕ) := by exact_mod_cast hk.trans hJP
  have main := hc p.2 (A.res p.2) (v066965 (R.J p.1)) (Λ (R.J p.1)) (𝒥 p.2 hw.1 hw.2) (w682037 b (R.J
      p.1))
    (hζ p.2 hw.1 hw.2).1 (w684300 ht).1 (w684300 ht).2 (fun x hx => ⟨(mem x hx).1,
        (mem x hx).2.trans w894491⟩) hP
  rw [(hζ p.2 hw.1 hw.2).2]
  intro E N β χ s hE hN hβ hs
  linarith [main E N β χ s hE hN hβ hs, w032394 _ hJP]

theorem w763269 {z : ℕ → ℝ} (hz : R.w300071 z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, w369767 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.w113581, (v780494 fun ω => ∃ α, E p α ω ≠ (w080701.v339805 (z p.1) 0 ω : ZMod _)) ≤
          (R.J p.1)⁻¹ ^ 4 := by
  choose E hE hle using fun p : ℕ × Nat.Primes => w651118 (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, hE, ?_⟩
  set K := Real.log (2 ^ (R.n + 1))
  have hK : 0 ≤ K := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have w641148 : ∀ᶠ J in atTop, ∀ P y : ℝ, 0 ≤ P → P ≤ 2 * J ^ 10 → Real.log J ^ 2 ≤ y →
      2 * P ^ R.n / Real.exp y ≤ J⁻¹ ^ 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10 * R.n + 5 + K),
        eventually_gt_atTop 0]
      with J ht w513829 P y hP0 hP hy
    have w683407 : Real.exp (Real.log J) = J := Real.exp_log w513829
    have w098123 : K + (10 * R.n + 4) * Real.log J ≤ Real.log J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 10 * R.n + 5 + K)]
    rw [div_le_iff₀ (Real.exp_pos y)]
    calc 2 * P ^ R.n ≤ 2 * (2 * J ^ 10) ^ R.n := by gcongr
      _ = J⁻¹ ^ 4 * (2 ^ (R.n + 1) * J ^ (10 * R.n + 4)) := by
        field_simp
        ring
      _ = J⁻¹ ^ 4 * Real.exp (K + ((10 * R.n + 4 : ℕ) : ℝ) * Real.log J) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, w683407]
      _ ≤ J⁻¹ ^ 4 * Real.exp y := by
          gcongr
          push_cast
          linarith
  filter_upwards [w124660 w641148, w595602, R.w150986.eventually hz.1] with p hb hw hm
  have w333658 : 0 ≤ z p.1 := (by unfold w913560.w195082; positivity : 0 ≤ R.w195082 p.1).trans hm
  refine (hle p w333658).trans ?_
  push_cast
  exact hb _ _ (by positivity) hw.2 hm

theorem w203927 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (w513829 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (w682037 b (J x) : ℝ) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have w463900 := Real.tendsto_log_atTop.comp w513829
  filter_upwards [h, w463900.eventually_gt_atTop 0, w463900.eventually_ge_atTop (10 / c)] with x hx h0 h1
  simp only [Function.comp] at h0 h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have small : 10 * (Real.log (J x))⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith [(div_le_iff₀ hc).1 h1]
  calc ‖f x‖ ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b := hx
    _ ≤ c * Real.log (J x) ^ b := by gcongr
    _ ≤ c * w682037 b (J x) := by
      gcongr
      exact w894491

theorem w615111 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  rw [pow_succ' t (k + 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem w757521 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have u := w615111 ht hb
  have s2 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have key : t ^ 2 * (t ^ b * (2 * t⁻¹ ^ 5)) = 2 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by
    field_simp
  have hu : 0 ≤ t⁻¹ * t ^ b := by positivity
  have w302158 : √e ≤ 1 := Real.sqrt_le_one.2 he
  calc 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e)
      = 2 * t ^ 2 * (2 + √e) + 4 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by linear_combination 2 * key
    _ ≤ 2 * t ^ 2 * 3 + 4 * 1 * (t⁻¹ * t ^ b) := by
      gcongr
      linarith
    _ ≤ 10 * t⁻¹ * t ^ b := by nlinarith

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : w453644} {y : ℕ → A.M.F} {w757149 : ℕ →
    Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem w196189 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (w861984 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ x, p i x ∧ q i x then hi.choose else (w861984 i).choose, fun i => ?_,
    h.mono fun i hi => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hi.choose_spec.1, (w861984 i).choose_spec]
  · dsimp only
    split_ifs
    exact hi.choose_spec.2

theorem w445740 (hA : d.w339979 c) (hT : ∀ᶠ J in atTop,
    w556548 d b C J (Λ J) (ζ J)) (hz : R.w300071 z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (w757149 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.w152852 (y i) ∧ w904492.w327685 (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧
          ∀ᶠ i in (R.U : Filter ℕ),
        w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (w080701.v339805 (z
            i) 0) (y i) (w757149 i)
          (err i) := by
  obtain ⟨w159613, c', hc', hmax⟩ := hz
  have good : ∀ᶠ i in (R.U : Filter ℕ), ∃ x : A.M.F × Finset ℕ × (Nat.Primes → ℝ),
      (A.w152852 x.1 ∧ w904492.w327685 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ w381683 d c b C (R.J i)
        (w927159 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (w080701.v339805 (z i) 0) x.1 x.2.1 x.2.2 :=
            by
    filter_upwards [w578634 hT, w159613, hmax, w578634 (Real.tendsto_log_atTop.eventually_ge_atTop (C :
        ℝ)),
      w578634 (eventually_ge_atTop 0)] with i hT w159613 hmax hC w513829
    have ht := hT.w865349
    unfold w913560.w195082 at w159613
    have w333658 : 0 ≤ z i := (by positivity : (0 : ℝ) ≤ Real.log (R.J i) ^ 2).trans w159613
    have lo : C * Real.log (R.J i) ≤ z i := by nlinarith
    have hi : z i ≤ 2 * R.J i := by nlinarith
    obtain ⟨y, w757149, err, h1, h2⟩ := hT.w119324 hA j lo hi (w080701.w355114 w513829 w333658
        0)
    exact ⟨(y, w757149, err), h1, h2⟩
  obtain ⟨f, hp, hq⟩ := w196189
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.w152852 x.1 ∧
        w904492.w327685 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (fun _ => ⟨(0, ∅, 0), v746865.w152852.v665726, w904492.w327685.v665726.v558824 (Nat.zero_le _)⟩) good
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hp, hq⟩

theorem v050269 (hc : 0 ≤ c) (hκ : Tendsto (fun J => w927159 J (Λ J) /
    (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.w300071 z) (h : ∀ᶠ i in (R.U : Filter ℕ),
        w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (w757149 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.v115716 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have w737277 : Tendsto R.J (R.U : Filter ℕ) atTop := R.w513829.mono_left R.hU
  have w491277 := Real.tendsto_log_atTop.comp w737277
  have t1 : Tendsto (fun i => 1 + 3 / √(Real.log (R.J i))) (R.U : Filter ℕ) (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp w491277)).const_mul
        3).const_add 1
    simpa [div_eq_mul_inv] using this
  have w317680 : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z)) := by
    obtain ⟨w159613, c', hc', hmax⟩ := hz
    have box : ∀ᶠ i in (R.U : Filter ℕ), z i / R.J i ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [w159613, hmax, w578634 (eventually_gt_atTop 0)] with i h1 h2 w513829
      unfold w913560.w195082 at h1
      exact ⟨div_nonneg ((sq_nonneg _).trans h1) w513829.le, (div_le_iff₀ w513829).2 (by nlinarith)⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => z i / R.J i)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have w747709 : Tendsto (fun i => 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b *
      Real.log (R.J i) ^ C +
      2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / ((w682037 b (R.J i) : ℝ) ^ 2 *
          R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    have up : Tendsto (fun J : ℝ => 2 * (Real.log J ^ (b + C + 2) / J) + 4 * c * (Real.log J ^ (2 *
        b + 12) / J))
        atTop (𝓝 0) := by
      simpa using ((w790793 _).const_mul 2).add ((w790793 _).const_mul (4 *
          c))
    refine squeeze_zero' ?_ ?_ (up.comp w737277)
    · filter_upwards [w578634 (eventually_gt_atTop 0),
        w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 0)]
        with i w513829 ht
      positivity
    · filter_upwards [w578634 (eventually_gt_atTop 0),
        w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
        with i w513829 ht
      have hl : (1 : ℝ) ≤ (w682037 b (R.J i) : ℝ) ^ 2 := one_le_pow₀ (w606152 ht)
      calc _ ≤ 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b * Real.log (R.J i) ^ C +
            2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / R.J i :=
            div_le_div_of_nonneg_left (by positivity) w513829 (le_mul_of_one_le_left w513829.le hl)
        _ = _ := by
          simp only [Function.comp]
          ring
  have lim := (((t1.mul_const ((j : ℝ) + 1)).mul (hκ.comp w737277)).mul w317680).add w747709
  rw [one_mul, add_zero] at lim
  refine ⟨_, lim, ?_⟩
  filter_upwards [h, w578634 (eventually_gt_atTop 0),
      w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
    with i hs w513829 ht T
  have hl : (0 : ℝ) < (w682037 b (R.J i) : ℝ) := zero_lt_one.trans_le (w606152 ht)
  refine (hs.height T).trans (le_of_eq ?_)
  simp only [Function.comp]
  field_simp

theorem w442916 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ),
    w381683 d c b C (R.J i) (w927159 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (w757149 i) (err i))
    (w316019 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
        R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n)} (w405995 : ∀ p,
        w369767 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.w113581, (v780494 fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.w420401 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.w113581]
      fun p => (w682037 b (R.J p.1) : ℝ) := by
  have w737277 : Tendsto R.J (R.U : Filter ℕ) atTop := R.w513829.mono_left R.hU
  have w503944 : ∀ᶠ p in R.w113581, (p.2 : ℕ) ∉ w757149 p.1 := by
    have hδ : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
      simpa using ((w402079.comp w737277).pow 3).const_mul 2
    have := R.w746752 w757149 _ hδ (h.mono fun i hi => hi.w057403)
    exact (R.w245861 (q := fun p => (p.2 : ℕ) ∉ w757149 p.1)).2 (this.mono fun _ hp _ => hp)
  have small : ∀ᶠ p in R.w113581, err p.1 p.2 ≤ 1 / R.J p.1 ^ 2 :=
    R.w077154 err (h.mono fun i hi => hi.w354834) w316019
  refine w203927 (w737277.comp R.w150986) ?_
  filter_upwards [R.w150986.eventually h, w595602, w503944, small, hat,
    w124660 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3),
    w124660 (R := R) (w839528 (b + 5) one_pos), w124660 (R :=
        R) (eventually_ge_atTop 8)]
    with p hs hw w373821 w032394 hp ht w462571 w376869
  have w513829 : 0 < R.J p.1 := by linarith
  rw [Real.rpow_one] at w462571
  have he : 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ 1 := by
    have e0 := hs.w354834 p.2
    calc _ ≤ 8 * R.J p.1 * (1 / R.J p.1 ^ 2) := by gcongr
      _ = 8 / R.J p.1 := by field_simp
      _ ≤ 1 := (div_le_one w513829).2 w376869
  rw [abs_of_nonneg dist_nonneg]
  exact (hs.red p.2 hw.1 hw.2 w373821 (E p) (w405995 p) hp).trans (w757521 ht hb he)

theorem v768555 (hA : d.w339979 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop,
    w556548 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => w927159 J (Λ J) / (w682037 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.w300071 z) (j :
        Fin R.n) :
    ∃ (L : w453644) (y : ℕ → A.M.F) (E : _), R.v322820 L z ∧ w668408 d R (fun i => w682037 b (R.J i)) y ∧
      w973788 R.U (fun i => d.D (y i) / ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.v115716 z ∧
      R.w648824 (fun _ : Unit => L) E ∧
      (fun p => dist (A.w420401 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.w113581]
        fun p => (w682037 b (R.J p.1) : ℝ) := by
  obtain ⟨y, w757149, err, hy, hs⟩ := w445740 hA hT hz j
  obtain ⟨g, hg, hle⟩ := v050269 hA.nonneg hκ hz hs
  obtain ⟨E, w405995, hat⟩ := w763269 hz
  have w737277 : Tendsto R.J (R.U : Filter ℕ) atTop := R.w513829.mono_left R.hU
  set M := |((j : ℝ) + 1) * κ * R.v115716 z| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have gb : ∀ᶠ i in (R.U : Filter ℕ), g i ≤ M :=
    hg.eventually_le_const (by simp only [M]; linarith [le_abs_self (((j : ℝ) + 1) * κ * R.v115716 z)])
  have w060318 : ∀ i, 0 ≤ d.D (y i) := fun i => d.w285291 (hy i).1
  have base : ∀ᶠ i in (R.U : Filter ℕ), 0 < (w682037 b (R.J i) : ℝ) ^ 2 * R.J i ∧
      d.D (y i) ≤ M * ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) ∧ ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ M * ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hle, gb, w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        w578634 (eventually_gt_atTop 0)]
      with i hi hg hl w513829
    have pos : 0 < (w682037 b (R.J i) : ℝ) ^ 2 * R.J i := by
      have := w606152 (b := b) hl
      positivity
    have all T := (hi T).trans (mul_le_mul_of_nonneg_right hg pos.le)
    exact ⟨pos, by simpa using all ∅, all⟩
  have w316019 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
      R.J i ^ 4 := by
    filter_upwards [base, w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        w578634 (eventually_ge_atTop M),
      w578634 (w839528 (2 * b + 2) one_pos)] with i hb hl w513829 w462571 T
    rw [Real.rpow_one] at w462571
    have hJ1 : 1 ≤ R.J i := hM.trans w513829
    have w079641 : (w682037 b (R.J i) : ℝ) ^ 2 ≤ R.J i :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (w133139 hl) 2).trans
        (by rw [← pow_mul]; convert w462571 using 2; ring)
    calc _ ≤ M * ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i) := by linarith [hb.2.2 T, w060318 i]
      _ ≤ R.J i * (R.J i * R.J i) := by gcongr
      _ ≤ R.J i ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤
          R.J i * (R.J i * R.J i))]
  refine ⟨fun i => w080701.v339805 (z i) 0, y, E, ⟨fun _ i => w373917 (z i), fun _ => hz, ?_⟩,
    ⟨fun i => (hy i).1, ⟨fun i => ⌊Real.log (R.J i) ^ (b + 5)⌋₊, fun i => (hy i).2, ?_⟩, ?_, ?_⟩,
        ?_,
    ⟨.of_forall w405995, ?_⟩, w442916 hb hs w316019 w405995 hat⟩
  ·
    refine (isBigO_zero (fun i => 1 / R.J i) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz.1] with i hi
    unfold w913560.w195082 at hi
    rw [w016296.w634907 (w373917 (z i))]
    exact (le_antisymm (w801650 ((sq_nonneg _).trans hi)) (Real.iSup_nonneg fun _ => abs_nonneg
        _)).symm
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [w578634 (w839528 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10)),
      w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 0)] with i h h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.floor_le (by positivity)).trans (h.trans (Real.le_norm_self _))
  ·
    refine w203927 w737277 ?_
    filter_upwards [hs, w578634 (Real.tendsto_log_atTop.eventually_ge_atTop 3)] with i hi hl
    have := w615111 hl hb
    have : 0 ≤ (Real.log (R.J i))⁻¹ * Real.log (R.J i) ^ b := by positivity
    nlinarith [hi.mean]
  ·
    refine IsBigO.of_bound M ?_
    filter_upwards [base] with i hi
    rw [Real.norm_of_nonneg (w060318 i), Real.norm_of_nonneg hi.1.le]
    exact hi.2.1
  ·
    have box : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((w682037 b (R.J i) : ℝ) ^ 2 *
        R.J i) ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [base] with i hi
      exact ⟨div_nonneg (w060318 i) hi.1.le, (div_le_iff₀ hi.1).2 hi.2.1⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (R.U.map fun i => d.D (y i) / ((w682037 b (R.J i) : ℝ) ^ 2 * R.J i))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    refine le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨a, ha⟩) hg ?_
    filter_upwards [hle, base] with i hi hb
    exact (div_le_iff₀ hb.1).2 (by simpa using hi ∅)
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hat, w124660 (R := R) (eventually_ge_atTop 1)] with p hp w513829
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact MeasureTheory.measureReal_nonneg), one_mul,
        one_div]
    refine hp.trans ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ w513829) (by
        norm_num)).trans ?_)
    simpa using le_abs_self (R.J p.1)⁻¹
end Lift

end w357961.w075803.w700974
