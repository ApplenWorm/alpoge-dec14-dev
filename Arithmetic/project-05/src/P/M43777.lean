module

public import P.M19073
public import P.M98904

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w016296
open w913560

section Index
variable {σ : Type} [Fintype σ]

theorem w344807 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := measureReal_mono fun ω => h ω

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg

theorem w537913 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    w514042 (w682678.map fun ω α => Z α ω % Q α) (Measure.pi fun α => w842384 (Q α)) ≤
      w514042 (w682678.map fun ω α => Z α ω) p + w514042 (p.map fun x α => x α % Q α) (Measure.pi fun α => w842384 (Q α)) := by
  have := fun α => w772196 (hQ α)
  exact (w460993 _ _ _).trans (add_le_add (w512642 (w080701.Loc.v361912 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem w609340 {E : w131897 → σ → ZMod q} (h : w369767 E) :
    w682678.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => w842384 q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := w772196 (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (w208564 l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, w738360 (Set.finite_Ico _ _), hc]
  by_cases w660186 : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (w660186 α).1 (w660186 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [w660186]
  · obtain ⟨α, hα⟩ := not_forall.1 w660186
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem w199108 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → w131897 → ZMod q} (h : w369767 fun ω α => E α ω) :
    w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q) ≤
      v780494 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← w609340 h]
  refine (w634201 ((w080701.Loc.v361912 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun w713276 => hcon ⟨α, w713276⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem w534442 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → w131897 → ZMod q,
    (w369767 fun ω α => E α ω) ∧ (v780494 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q) := by
  obtain ⟨E₀, -, -, w636585, -⟩ := w080701.w945056 (σ → ZMod q) ∅
  have w957407 : Loc fun ω α => (Z α ω : ZMod q) := (w080701.Loc.v361912 l).comp fun x α => (x α : ZMod q)
  have w797567 : Loc fun ω α => Z α ω % (q : ℤ) := (w080701.Loc.v361912 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := w636585.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := w636585.1
  obtain ⟨I', hI'⟩ := w957407
  obtain ⟨g, -, hg⟩ := w080701.w872715 (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q)) fun A => by
      rw [← w609340 w636585, w215416]
      have h := (abs_sub_le_iff.1 (w432948 (w682678.map fun ω α => ((E₀ ω α).val : ℤ))
        (w682678.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (w208564 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (w208564 w797567) MeasurableSet.of_discrete] at h
      simpa [v780494] using h
  exact ⟨fun α ω => w205776 g E₀ ω α, w636585.w205776 g, (w344807 fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def w474792 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem w423247 [DecidableEq σ] {α γ : σ} (w713276 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (w474792 α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [w474792, hδ, w713276.symm, ← mul_assoc, hb']
  · simp [w474792, hδ]

end Hom

variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem w877641 : ∀ᶠ p in R.w072617, p.2.Prime := by
  filter_upwards [R.w450365, R.w887457.eventually (w508728.eventually_ge_atTop 1)] with p h w513829
  exact (R.w164950 h w513829).1

theorem w246135 {f g : ℕ × ℕ → ℝ} :
    f =O[R.w072617] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.w113581] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.w245861]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, w877641] with p hp hP using hp hP

theorem w170398 {Z : σ → w453644} : R.w212643 Z ↔
    (fun p : ℕ × Nat.Primes => w514042 (w682678.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => w842384 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.w113581] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact w246135

theorem w553156 : ∀ᶠ p in R.w113581, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.w195082 p.1) := by
  rw [R.w245861]
  have w463900 := (Real.tendsto_log_atTop.comp (w508728 (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.w450365, R.w887457.eventually (w508728.eventually_ge_atTop 2), R.w887457.eventually w463900]
    with p h w513829 hl _
  have hP := (R.w164950 h (by linarith)).2.2.1
  have w632629 : 0 < R.J p.1 := by linarith
  have w206190 : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have w308160 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log w632629]
        ring
    _ ≤ Real.exp (R.w195082 p.1) := by
        rw [w195082, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl w308160)

theorem w997315 {z : ℕ → ℝ} (hz : R.w300071 z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.v860484 (w220534 Q))
    (h : R.v115716 (fun i => Real.log (Q i)) < R.v115716 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have w463900 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w508728
  have h₁ := w463900.add hQ.w457222.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.v840176 h, w171240] with i hi w513829
  have w307765 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right w513829, ← Real.log_mul w513829.ne' w307765.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos w513829 w307765)).1 hi).le

theorem w266805 {u : v998482} (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w113581, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.w042499 u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem w813058 [DecidableEq σ] [DecidableEq τ] {Z : σ → w453644} {E} (h : R.w648824 Z E) {Z' : τ → w453644}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.w113581, Function.Surjective (Φ p))
    (w512847 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.w648824 Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, w945152 h.2 (fun _ => w814336 _) (Eventually.of_forall fun p => w344807 fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (w080701.w904530 _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun w713276 => hcon ⟨α, w713276⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (w512847 p ω)) β)

end w357961.w075803.w016296
