module

public import P.M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w024046
variable {R : w913560}

theorem v766686 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.w113581, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.w150986.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem w248144 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → w453644} {E}
    (h : @w913560.w648824 R σ _ d Z E) : @w913560.w648824 R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem w907137 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.w113581 (𝓝 0) := by
  have w513829 := w913560.w508728.comp R.w150986
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp w513829
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [w513829.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [w513829.eventually_ge_atTop 1, w016296.w553156 (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem w689912 {D : ∀ p : ℕ × Nat.Primes, w131897 → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.w113581, Loc (D p))
    (h : (fun p => v780494 fun ω => D p ω ≠ 0) =O[R.w113581] fun p => 1 / R.J p.1) :
    Tendsto (fun p => w080701.H (D p)) R.w113581 (𝓝 0) := by
  have small : Tendsto (fun p => v780494 fun ω => D p ω ≠ 0) R.w113581 (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (w913560.w508728.comp R.w150986))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (v780494 fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.w113581 (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (w907137.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => w080701.w763856 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using w080701.w304879 hp 0

theorem w679823 {Z : Unit → w453644} {E E'} (h : R.w648824 Z E) (h' : R.w648824 Z E') :
    Tendsto (fun p => w080701.H fun ω => E p () ω - E' p () ω) R.w113581 (𝓝 0) := by
  refine w689912 ((h.1.and h'.1).mono fun p hp => (hp.1.1.v908891 hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine w016296.w945152 (h.2.add h'.2) (fun _ => w016296.w814336 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end w357961.w075803.w024046
