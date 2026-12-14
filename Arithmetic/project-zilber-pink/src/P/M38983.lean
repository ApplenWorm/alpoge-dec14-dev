module
public import P.M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w024046
variable {R : w913560}

theorem v766686 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.w113581, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra w713276
  obtain ⟨p, hp, hq⟩ :=
    ((R.w150986.eventually (Ultrafilter.eventually_not.2 w713276)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem w248144 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → w453644} {E}
    (h : @w913560.w648824 R σ _ d Z E) : @w913560.w648824 R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem w907137 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.w113581 (𝓝 0) := by
  have w513829 := w913560.w508728 (R := R)
  have w054873 : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w513829
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop w513829
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [w513829.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.w113581, (p.2 : ℕ) ∈ R.w247121 p.1 :=
    R.w245861.2 (R.w450365.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (w054873.comp R.w150986)
  · filter_upwards [R.w150986.eventually (w513829.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.w150986.eventually (w513829.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.w164950 hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem w689912 {D : ∀ p : ℕ × Nat.Primes, w131897 → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.w113581, Loc (D p))
    (h : (fun p => v780494 fun ω => D p ω ≠ 0) =O[R.w113581] fun p => 1 / R.J p.1) :
    Tendsto (fun p => w080701.H (D p)) R.w113581 (𝓝 0) := by
  have w632629 : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.w113581 (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((w913560.w508728 (R := R)).comp R.w150986)
  have hε : Tendsto (fun p => v780494 fun ω => D p ω ≠ 0) R.w113581 (𝓝 0) := h.trans_tendsto w632629
  have w463900 : Tendsto (fun p => (v780494 fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.w113581 (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (w907137 (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add w463900
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => w080701.w763856 _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := w080701.w304879 hp 0
  rw [ZMod.card] at hF
  exact hF

theorem w679823 {Z : Unit → w453644} {E E'} (h : R.w648824 Z E) (h' : R.w648824 Z E') :
    Tendsto (fun p => w080701.H fun ω => E p () ω - E' p () ω) R.w113581 (𝓝 0) := by
  refine w689912 ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.v908891 hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (v780494 fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (v780494 fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        v780494 fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : w131897 → Prop, 0 ≤ v780494 A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end w357961.w075803.w024046
