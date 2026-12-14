module

public import P.M69931
import P.M67495

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w255221
open w913560
variable {R : w913560}

theorem w392126 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem w843098 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, w016296.w171240] with i hi w513829
  exact ((div_lt_div_iff_of_pos_right w513829).1 hi).le

theorem w395248 {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.w300071 f :=
  (w341503 (w843098 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp w508728)
    hf h0) h2 hf).1

theorem w088464 {Y : w453644} (hY : R.v721114 Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.w098372 Y fun i => Real.exp (f i) / R.J i := by
  refine w045432.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [w843098 (w547866.w862845 (s / 2) 1) hf (half_lt_self h0), w016296.w171240] with i hi w513829
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ w513829, ← Real.exp_log w513829, ← Real.exp_add, Real.exp_log w513829]
  exact Real.exp_le_exp.2 (by linarith)

theorem w684383 {Z Y : w453644} {z} (w512847 : R.v322820 Z z) (hz : 0 < R.v115716 z) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) : R.v322820 (Z + Y) z := by
  have ind : R.w172008 Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => w859181 _ _) fun i => ?_
    have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((w208564 (w512847.1 () i)).prodMk (w208564 (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (w208564 (hY i))] at this
  refine (w460051 w512847 (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using w088464 hb (w512847.2.1 ()).v840176 hz

theorem w078645 {s : ℝ} (hs : 0 < s) : ∃ u, (v921748.inf u).v364617 R ∧ (v921748.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [w508728.eventually_ge_atTop 2] with i w513829
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (v921748.inf u).depth R = s := by
    refine w913560.v999886
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (w547866.w862845 s 0) (w547866.w862845 s 1) ?_ ?_)
    · filter_upwards [w016296.w171240] with i w513829
      refine div_le_div_of_nonneg_right ?_ w513829.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, w016296.w171240] with i hi w513829
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) w513829.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [w016296.w171240] with i w513829
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs w513829)
  · filter_upwards [up, w016296.w171240] with i hi w513829
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self w513829.le]

noncomputable def w473205 (R : w913560) (𝔭 : v921748) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : v921748} {z : ℕ → ℝ}

theorem w961964 : w473205 R 𝔭 z 0 = z := by
  funext i
  simp [w473205]

private theorem w339146 (w233979 : 𝔭.v364617 R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, v921748.depth] using
    w233979.2.1.w457222.1.add (w547866.w625559.const_mul k)

theorem w174033 (w233979 : 𝔭.v364617 R) (hz : R.w300071 z) (α : ℕ) :
    Tendsto (fun i => w473205 R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z - α * 𝔭.depth R)) := by
  simpa only [w473205, sub_div, mul_div_assoc] using hz.v840176.sub ((w339146 w233979 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : w370565 R a b c)

theorem w078492 (hn : 0 < R.n) (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (hz : R.w300071 z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.v115716 z) : W.tow678855.w348885 𝔭 Set.univ ρ (w473205 R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.v115716 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.w300071 (w473205 R 𝔭 z α) := fun α hα =>
    w395248 (w174033 w233979 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.w748896.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.w479766 hn w233979 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using w843098 (w339146 w233979 1) (w174033 w233979 hz _) (above (α + 1) hα)
    · simp only [w473205]
      push_cast
      ring
  · filter_upwards [w547866.w831814 w233979, w233979.1, w508728.eventually_ge_atTop 1] with i hm hu w513829
    have e : w473205 R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + w473205 R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [w473205]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.v490912 i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ w513829 (by norm_num)

end w357961.w075803.w255221
