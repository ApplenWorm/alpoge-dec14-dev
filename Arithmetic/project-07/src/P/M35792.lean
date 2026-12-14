module

public import P.M38207
import P.M87397
import P.M08401

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
theorem w681517 {ι : Type} [Fintype ι] (𝔭 : ι → v921748) (p : ∀ a, (S.v485645 (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).v364617 R) (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.v485645 _).w427330 x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.v485645 _).w427330 z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.v485645 _).w427330 (x ⊞ z) (p a) := by
  have := w556957 h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem w093220 (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (v921748.fin fun i => ∏ P ∈ Ps i, P).v364617 R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.v485645 (.fin P)).ν x) ((S.v485645 (.fin P)).ν y) ≤ e) :
    dist ((S.v485645 (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.v485645 (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.w124151 h (fun i => w239379 (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem w208119 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem w514979 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.w681733.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem w304142 {v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.v208099 y x.1) (hw : S.v208099 w z.1) (hy' : S.v208099 y' x'.1) (hw' : S.v208099 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((v921748.fin v).depth R * (dist x x' * w225675 z + w225675 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.w464261 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.w464261 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.w208119 w573381.w457222.1 (hy.w470667 hy') hw.w753148).add
    (S.w208119 w573381.w457222.1 hy'.w753148 (hw.w470667 hw')), ?_⟩
  filter_upwards [S.w514979] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (v746865.w152468 _ _ _ _ _) hi

private theorem w602477 {v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) {x z : S.X} {y w}
    (hy : S.v208099 y x.1) (hw : S.v208099 w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((v921748.fin v).depth R * (w225675 x * w225675 z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.w464261 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.w208119 w573381.w457222.1 hy.w753148 hw.w753148, ?_⟩
  filter_upwards [S.w514979] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (v746865.w421578 _ _ _) hi

private theorem w843363 {v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) {x z : S.X} {y w}
    (hy : S.v208099 y x.1) (hw : S.v208099 w z.1) :
    Tendsto (fun i => S.A.w464261 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (w973788 R.U fun i => S.A.w464261 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.w602477 w573381 hy hw
  refine w329950 R.U (C := (v921748.fin v).depth R * (w225675 x * w225675 z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem w495121 {v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) {x z : S.X} {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) :
    Tendsto (fun i => S.A.w464261 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.w118274 v x z)) := by
  have lim := S.w843363 w573381 h h'
  have w285976 := S.w843363 w573381 (S.w851747 x) (S.w851747 z)
  obtain ⟨f, hf, le⟩ := S.w304142 w573381 h h' (S.w851747 x) (S.w851747 z)
  obtain ⟨g, hg, le'⟩ := S.w304142 w573381 (S.w851747 x) (S.w851747 z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub w285976) hf le
  have low := le_of_tendsto_of_tendsto (w285976.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem w018373 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (y z : S.X) :
    S.w118274 u y z = (v921748.fin u).depth R * (S.v485645 _).w427330 y ((S.v485645 (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.w797018 hu).w284144 z _ (S.w851747 z)
  rw [e]
  refine w364654 ((S.w885069 hu ((S.w797018 hu).w949475 y _ _ (S.w851747 y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [v921748.u, h] at hi
  rw [v746865.w119051 (Int.natCast_ne_zero.2 h0) _ _ (v928440 (u i)) fun ℓ hℓ =>
    v728124.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [v746865.w087282, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem w140549 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (v921748.fin u).v364617 R)
    (hd : (v921748.fin v').depth R = 0) (w573381 : R.v860484 (w220534 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.w118274 v y z = (v921748.fin u).depth R * (S.v485645 _).w427330 y ((S.v485645 (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, w305471, -⟩ := (S.w851747 z).smul (r : ℝ≥0)
  have lim := S.w495121 hu.2.1 (z := (r : ℝ≥0) • z) (S.w851747 y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (w305471 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.w550198)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ w573381.w457222.1
  have err := (S.w208119 depth (S.w851747 y).w753148 (S.w851747 z).w753148).add
    (S.w208119 hu.w019688 (S.w851747 y).w753148 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.w018373 hu]
  refine w364654 (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.w514979, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [v921748.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (v746865.w255571 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem w375343 (v) (y z : S.X) (hd : (v921748.fin v).depth R = 0) (w573381 : R.v860484 (w220534 v)) : S.w118274 v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.w602477 w573381 (S.w851747 y) (S.w851747 z)
  rw [hd, zero_mul] at lim
  exact w364654 (squeeze_zero_norm' le lim)
theorem w166576 (v) (y z y' z' : S.X) (w573381 : R.v860484 (w220534 v)) : S.w118274 v y z - S.w118274 v y' z' ≤
    (v921748.fin v).depth R * (dist y y' * w225675 z + w225675 y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.w304142 w573381 (S.w851747 y) (S.w851747 z) (S.w851747 y') (S.w851747 z')
  exact le_of_tendsto_of_tendsto ((S.w495121 w573381 (S.w851747 y) (S.w851747 z)).sub
    (S.w495121 w573381 (S.w851747 y') (S.w851747 z'))) lim le

private theorem w061430 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem w641762 : (v921748.inf (u₀ R)).v364617 R ∧ (v921748.inf (u₀ R)).depth R = 1 := by
  have ev := R.w508728.eventually_ge_atTop 1
  have depth : (v921748.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.w508728 (a := 1)).const_add 1
    refine w913560.v999886 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (w061430 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := w061430 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (w061430 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [v921748.u, w220534, Int.cast_natCast, Nat.abs_cast]
  exact (w061430 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.v860484 (w220534 c))
include hac hc
omit hc in
private theorem w429990 (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem w469012 : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.v115716 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.v115716 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.w508728.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.v115716 fun i => Real.log (c i / a i))) := by
    refine w913560.v064218 (C := R.v115716 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.w457222.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem w639285 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (v921748.inf u).v364617 R)
    (hξ : R.v115716 (fun i => Real.log (c i / a i)) = ξ * (v921748.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.w731718 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((v921748.inf u).depth R * (S.v485645 _).w427330 x ((S.v485645 (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (w469012 hac hc).1.div hu.w019688 hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.w885069 hu (((S.w894015 hu).w731718 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (w429990 hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.w681733] with i ⟨_, w513829⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem w608618 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.w731718 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.w992900 a c x z)) := by
  have lim := S.w639285 hac hc (ξ := (R.v115716 fun i => Real.log (c i / a i)).toNNReal) w641762.1
    (by rw [w641762.2, mul_one, Real.coe_toNNReal _ (w469012 hac hc).2]) h h' hρ
  rwa [w641762.2, one_mul] at lim
theorem w786942 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (v921748.inf u).v364617 R)
    (hξ : R.v115716 (fun i => Real.log (c i / a i)) = ξ * (v921748.inf u).depth R) :
    S.w992900 a c y z = (v921748.inf u).depth R * (S.v485645 _).w427330 y ((S.v485645 (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.w727006 w641762.1).w072256 _ y z)
    ((((S.w727006 hu).w072256 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := w184833 (w669250 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, w318804⟩ := w184833 (w669250 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (w318804 i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.w639285 hac hc hu hξ hw hw' hρ) (S.w608618 hac hc hw hw' hρ)
end v232698

end w357961.w075803
