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
  refine measureReal_mono fun ω (hω : N' i < _) => ?_
  simp only [w908549, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

theorem w291607 {Z : w453644} {V : τ → w453644} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i))
    (h : R.w172008 Z V) (β : τ) :
    R.w045432 fun i =>
      w514042 (w682678.map fun ω => (Z i ω, V β i ω)) ((w682678.map (Z i)).prod (w682678.map (V β i))) := by
  refine w045432.mono h (fun _ => w859181 _ _) fun i => ?_
  have hV := w628370 (l' · i)
  have key := w095889 (w682678.map fun ω => (Z i ω, fun α => V α i ω))
    ((w682678.map (Z i)).prod (w682678.map fun ω α => V α i ω)) (Prod.map id fun x : τ → ℤ => x β)
  rw [Measure.map_map Measurable.of_discrete ((w208564 (l i)).prodMk hV),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete hV] at key
  exact key

theorem w599847 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.w172008 Z V) (u : v998482) (β : τ)
    (hb : R.w098372 (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.v322820 (Z + u • V β) z ∧ R.w172008 (Z + u • V β) V :=
  w460051 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem w481502 {Z Z' : w453644} {z} (h : R.v322820 Z z) (l : ∀ i, Loc (Z' i))
    (e : R.w327375 Z Z') : R.v322820 Z' z :=
  v490046.w558811 h (fun _ => l) (w925444 h.1 (fun _ => l) fun _ => e)

theorem w527621 (V : w453644) {Z Z' : w453644} (e : R.w327375 Z Z') : R.w327375 (V + Z) (V + Z') := by
  simpa only [w327375, Pi.add_apply, ne_eq, add_right_inj] using e

theorem w595833 {X Y : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) :
    R.v490046 ![Y, X] ![y, x] := by
  convert h.comp (Equiv.swap (0 : Fin 2) 1).toEmbedding using 1 <;>
    funext j <;> fin_cases j <;> rfl

theorem w286778 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.w172008 Z V) (β : τ) {v} (w573381 : R.v322820 (V β) v) : R.v490046 ![Z, V β] ![z, v] := by
  have ho := v490046.option w573381 h (hi.comp (h.1 ()) l fun (_ : Unit) _ x => x β)
  let e : Fin 2 ↪ Option Unit :=
    ⟨![none, some ()], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert ho.comp e using 1 <;> funext j <;> fin_cases j <;> rfl

theorem w174995 {u : v998482} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  have step : ∀ k ≤ r, ∀ᶠ i in (R.U : Filter ℕ),
      (u i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
    intro k
    induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => by simp
    | succ k ih =>
      intro hk
      filter_upwards [ih (by omega), h k (by omega), w508728.eventually_ge_atTop 1]
        with i a b w513829
      have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
      have hx : (u i : ℝ) * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) :=
        (le_mul_of_one_le_left (by positivity) w513829).trans (by simpa only [mul_assoc] using b)
      calc (u i : ℝ) ^ (k + 1) * Real.exp (z (k + 1) i)
          = (u i : ℝ) ^ k * ((u i : ℝ) * Real.exp (z (k + 1) i)) := by ring
        _ ≤ (u i : ℝ) ^ k * Real.exp (z k i) := by gcongr
        _ ≤ _ := a
  filter_upwards [step r le_rfl] with i hi
  have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
  simpa [Pi.pow_apply, abs_pow, abs_of_nonneg hu'] using hi

theorem w688543 (𝔭 : v921748) (i : ℕ) : 0 ≤ 𝔭.v490912 i := by
  cases 𝔭 <;> simp [v921748.v490912, w220534]

noncomputable abbrev w473205 (R : w913560) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem w034508 {i : ℕ} (w513829 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i :=
  (one_le_pow₀ w513829).trans (Nat.le_ceil _)

theorem w449097 {i : ℕ} (w513829 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i := by
  have h₁ := w034508 w513829
  have h₂ : 1 ≤ R.J i ^ 2 := one_le_pow₀ w513829
  nlinarith

theorem w054213 {i : ℕ} (w513829 : 1 ≤ R.J i) : Real.exp (w473205 R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (by linarith [w449097 w513829])

theorem w174033 : Tendsto (fun i => w473205 R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have w463900 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (w508728 (R := R))).const_mul 13
  rw [mul_zero] at w463900
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w463900 ?_ ?_ <;>
    filter_upwards [w508728.eventually_ge_atTop 4] with i w513829
  · exact div_nonneg (Real.log_nonneg (w449097 (by linarith))) (by linarith)
  have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R.J i ^ 10 by positivity)
    have := one_le_pow₀ (n := 10) (show 1 ≤ R.J i by linarith)
    unfold w913560.P₀
    linarith
  have hle : w473205 R i ≤ Real.log (R.J i ^ 13) := Real.log_le_log
    (by linarith [w449097 (R := R) (i := i) (by linarith)])
    (by nlinarith [pow_pos (show 0 < R.J i by linarith) 12])
  rw [Real.log_pow] at hle
  simp only [Function.comp_apply, id, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

theorem w128868 {z : ℕ → ℝ} (h : R.w300071 z) (k : ℕ) :
    R.w300071 fun i => z i + k * w473205 R i := by
  obtain ⟨h0, c, hc, h1⟩ := h
  have ht := (w174033 (R := R)).const_mul (k : ℝ)
  rw [mul_zero] at ht
  refine ⟨?_, (c + 2) / 2, by linarith, ?_⟩ <;>
    filter_upwards [h0, h1, w508728.eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 - c) / 2 by linarith))] with i a b w513829 d
  · have := Real.log_nonneg (w449097 w513829)
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at d
  nlinarith

variable {P : ℕ → ℕ}

private theorem w948891 {i p : ℕ} (hp : p ∈ R.w247121 i) (w513829 : 2 ≤ R.J i) :
    (p : ℝ) ≤ R.J i ^ 11 := by
  nlinarith [(R.w164950 hp (by linarith)).2.2.1, pow_pos (show 0 < R.J i by linarith) 10]

theorem w280348 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) : (v921748.fin P).v364617 R := by
  refine ⟨hP.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h => by cases h⟩
  filter_upwards [hP, w508728.eventually_ge_atTop 2] with i hi w513829
  rw [show (11 : ℝ) * R.J i = ((11 : ℕ) : ℝ) * R.J i by norm_num, Real.exp_nat_mul]
  simp only [w220534, v921748.u, Int.cast_natCast, Nat.abs_cast]
  exact (w948891 hi w513829).trans (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (R.J i)]) 11)

theorem w903420 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) {z : ℕ → ℝ}
    (hz : R.w300071 z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, w508728.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp w508728).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)]
    with i hi w159613 w513829 (hL : _ ≤ Real.log (R.J i))
  refine ⟨Nat.one_le_pow _ _ (Finset.mem_filter.1 hi).2.pos, ?_⟩
  calc R.J i * ((P i ^ r : ℕ) : ℝ) ≤ R.J i * (R.J i ^ 11) ^ r := by
        push_cast; gcongr; exact w948891 hi w513829
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 (by
        nlinarith [show R.w195082 i = Real.log (R.J i) ^ 2 from rfl,
          Real.log_nonneg (by linarith : (1 : ℝ) ≤ R.J i)])

def v687809 (Q : ℕ → ℕ) (X X₂ : w453644) : w453644 := fun i ω => (X₂ i ω - X i ω) / Q i

theorem w764005 (Q : ℕ → ℕ) {X X₂ : w453644} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (v687809 Q X X₂ i) :=
  ((l₂ i).v908891 (l i)).comp fun p => (p.1 - p.2) / (Q i : ℤ)

theorem w225397 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X X₂) :
    R.w327375 X₂ (X + w220534 Q • v687809 Q X X₂) := by
  refine w045432.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  simp only [Pi.add_apply, w908549, v687809, w220534, Int.mul_ediv_cancel' hc.dvd]
  ring

theorem w698971 (Q : ℕ → ℕ) {X X₂ : w453644} {z} (h : R.v322820 X z) (h₂ : R.v322820 X₂ z)
    {N : ℕ → ℝ} (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) :
    R.w098372 (v687809 Q X X₂) N := by
  refine w045432.mono' (h.v746011.add h₂.v746011) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
  have hq : |v687809 Q X X₂ i ω| ≤ |X₂ i ω| + |X i ω| :=
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  have hq' : |(v687809 Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ)| + |(X i ω : ℝ)| := by exact_mod_cast hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

end w357961.w075803.w262676
