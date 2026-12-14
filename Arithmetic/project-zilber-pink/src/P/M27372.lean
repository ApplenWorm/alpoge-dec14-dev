module

public import P.M69931
import P.M67495

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w255221
open w913560
variable {R : w913560}

theorem w392126 {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem w843098 {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [w508728.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i w513829 hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right w513829).1 hi]

theorem w395248 {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.w300071 f := by
  have hm : Tendsto (fun i => R.w195082 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto w508728).tendsto_div_nhds_zero
  exact (w341503 (w843098 hm hf h0) h2 hf).1

theorem w088464 {Y : w453644} (hY : R.v721114 Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.w098372 Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [w843098 (w547866.w862845 (s / 2) 1) hf (by linarith),
    w508728.eventually_gt_atTop 0] with i hi w513829
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log w513829, mul_div_cancel_right₀ _ w513829.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem w684383 {Z Y : w453644} {z} (w512847 : R.v322820 Z z) (hz : 0 < R.v115716 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) : R.v322820 (Z + Y) z := by
  have hs : R.w300071 z := w512847.2.1 ()
  have hn : R.w172008 Z fun _ : Unit => Y := by
    refine hi.mono (fun i => w859181 _ _) fun i => ?_
    have mZ := w208564 (w512847.1 () i)
    have w117776 := w208564 (hY i)
    have w871141 : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert w095889 _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap w871141) (mZ.prodMk w117776)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id w871141, Measure.map_id, Measure.map_map w871141 w117776]; rfl
    all_goals infer_instance
  exact (w460051 w512847 (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using w088464 hb hs.v840176 hz⟩).1

theorem w078645 {s : ℝ} (hs : 0 < s) : ∃ u, (v921748.inf u).v364617 R ∧ (v921748.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [w508728.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have w974735 := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (w508728 (R := R)))
  rw [add_zero] at w974735
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w974735 ?_ ?_ <;>
      filter_upwards [hb] with i ⟨w513829, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (v921748.inf u).depth R = s := w913560.v999886 ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨w513829, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [w220534, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def w473205 (R : w913560) (𝔭 : v921748) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : v921748} {z : ℕ → ℝ}

theorem w961964 : w473205 R 𝔭 z 0 = z := by
  funext i; simp [w473205]

private theorem w339146 (w233979 : 𝔭.v364617 R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := w233979.2.1.w457222.1.add ((w547866.w625559 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem w174033 (w233979 : 𝔭.v364617 R) (hz : R.w300071 z) (α : ℕ) :
    Tendsto (fun i => w473205 R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 z - α * 𝔭.depth R)) :=
  (hz.v840176.sub ((w339146 w233979 5).const_mul (α : ℝ))).congr fun i => by simp only [w473205]; ring

variable {a b c : ℕ → ℕ} (W : w370565 R a b c)

theorem w078492 (hn : 0 < R.n) (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (hz : R.w300071 z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.v115716 z) : W.tow678855.w348885 𝔭 Set.univ ρ (w473205 R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.w300071 (w473205 R 𝔭 z α) := fun α hα =>
    w395248 (w174033 w233979 hz α) (by linarith [hle α hα])
      (by linarith [hz.w748896.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have w424931 : ∀ α i, w473205 R 𝔭 z α i =
      w473205 R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [w473205]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.w479766 hn w233979 hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [w424931 α i, add_assoc]))
    refine (w843098 (w339146 w233979 1) (w174033 w233979 hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [w547866.w831814 w233979, w508728.eventually_ge_atTop 1, w233979.1]
      with i hm w513829 hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [w424931 α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.v490912 i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.v490912 i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ w513829 (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (w473205 R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end w357961.w075803.w255221
