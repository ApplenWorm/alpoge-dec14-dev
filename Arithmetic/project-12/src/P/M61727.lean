module

public import P.M63356

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w262676
open w913560

variable {R : w913560} {τ : Type} [Fintype τ]

theorem w937337 {Y : w453644} {N N' : ℕ → ℝ} (h : R.w098372 Y N) {u : v998482}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.w098372 (u • Y) N' := by
  refine w045432.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem w291607 {Z : w453644} {V : τ → w453644} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.w172008 Z V)
    (β : τ) : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, V β i ω)) ((w682678.map (Z i)).prod (w682678.map (V β i))) := by
  refine w045432.mono h (fun _ => w859181 _ _) fun i => ?_
  have := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω)) ((w682678.map (Z i)).prod (w682678.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((w208564 (l i)).prodMk (w628370 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (w628370 (l' · i))] at this

theorem w599847 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.w172008 Z V) (u : v998482) (β : τ) (hb : R.w098372 (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.v322820 (Z + u • V β) z ∧ R.w172008 (Z + u • V β) V :=
  w460051 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem w481502 {Z Z' : w453644} {z} (h : R.v322820 Z z) (l : ∀ i, Loc (Z' i)) (e : R.w327375 Z Z') :
    R.v322820 Z' z :=
  v490046.w558811 h (fun _ => l) (w925444 h.1 (fun _ => l) fun _ => e)

theorem w527621 (V : w453644) {Z Z' : w453644} (e : R.w327375 Z Z') : R.w327375 (V + Z) (V + Z') :=
  w045432.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem w595833 {X Y : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) : R.v490046 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem w286778 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.w172008 Z V) (β : τ) {v} (w573381 : R.v322820 (V β) v) : R.v490046 ![Z, V β] ![z, v] :=
  w016296.w492302 h w573381 (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem w174995 {u : v998482} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, w508728.eventually_ge_atTop 1]
      with i h₁ h₂ w513829
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) w513829
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem w688543 (𝔭 : v921748) (i : ℕ) : 0 ≤ 𝔭.v490912 i := by
  cases 𝔭 <;> simp [v921748.v490912]

noncomputable abbrev w473205 (R : w913560) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem w034508 {i : ℕ} (w513829 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ w513829).trans (Nat.le_ceil _)

theorem w449097 {i : ℕ} (w513829 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (w034508 w513829)

theorem w054213 {i : ℕ} (w513829 : 1 ≤ R.J i) : Real.exp (w473205 R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (w449097 w513829))

theorem w174033 : Tendsto (fun i => w473205 R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have w463900 : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (w508728 (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ w463900
  · filter_upwards [w508728.eventually_ge_atTop 1] with i w513829
    exact div_nonneg (Real.log_nonneg (w449097 w513829)) (zero_le_one.trans w513829)
  · filter_upwards [w508728.eventually_ge_atTop 2] with i w513829
    have hJ1 : 1 ≤ R.J i := one_le_two.trans w513829
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (w449097 hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem w128868 {z : ℕ → ℝ} (h : R.w300071 z) (k : ℕ) : R.w300071 fun i => z i + k * w473205 R i := by
  refine (w341503 ?_ h.w748896.2 ?_).1
  · filter_upwards [h.1, w508728.eventually_ge_atTop 1] with i hi w513829
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (w449097 w513829))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.v840176.add (w174033.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem w280348 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) : (v921748.fin P).v364617 R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, w508728.eventually_ge_atTop 1] with i hi w513829 using (R.w164950 hi w513829).1.two_le
  · filter_upwards [hP, w508728.eventually_ge_atTop 2] with i hi w513829
    have w354342 : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((w220534 (v921748.fin P).u i : ℤ) : ℝ)| = P i := by simp [v921748.u]
      _ ≤ 2 * R.J i ^ 10 := (R.w164950 hi (one_le_two.trans     w513829)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact w513829.trans w354342
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem w903420 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) {z : ℕ → ℝ} (hz : R.w300071 z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, w508728.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp w508728).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz w513829 w463900
  obtain ⟨hprime, -, w974735, -⟩ := R.w164950 hi (one_le_two.trans w513829)
  have hpos : 0 < R.J i := two_pos.trans_le w513829
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact w974735.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right w463900 (Real.log_nonneg (one_le_two.trans w513829)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def v687809 (Q : ℕ → ℕ) (X X₂ : w453644) : w453644 := fun i ω => (X₂ i ω - X i ω) / Q i

theorem w764005 (Q : ℕ → ℕ) {X X₂ : w453644} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (v687809 Q X X₂ i) :=
  ((l i).v908891 (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem w225397 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X X₂) : R.w327375 X₂ (X + w220534 Q • v687809 Q X X₂) := by
  refine w045432.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem w698971 (Q : ℕ → ℕ) {X X₂ : w453644} {z} (h : R.v322820 X z) (h₂ : R.v322820 X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.w098372 (v687809 Q X X₂) N := by
  refine w045432.mono' (w045432.add h.v746011 h₂.v746011) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(v687809 Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(v687809 Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end w357961.w075803.w262676
