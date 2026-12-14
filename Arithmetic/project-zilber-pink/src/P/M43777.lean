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

theorem w344807 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  exact measureReal_mono fun ω hω => h ω hω

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := by
  exact measureReal_nonneg

theorem w537913 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    w514042 (w682678.map fun ω α => Z α ω % Q α) (Measure.pi fun α => w842384 (Q α)) ≤
      w514042 (w682678.map fun ω α => Z α ω) p + w514042 (p.map fun x α => x α % Q α) (Measure.pi fun α => w842384 (Q α)) := by
  have := fun α => w772196 (hQ α)
  have hm' : Measurable fun ω α => Z α ω % Q α :=
    w208564 ((w080701.Loc.v361912 l).comp fun x α => x α % Q α)
  have : IsProbabilityMeasure (w682678.map fun ω α => Z α ω % Q α) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf : Measurable fun (x : σ → ℤ) α => x α % Q α := Measurable.of_discrete
  have : IsProbabilityMeasure (p.map fun x α => x α % Q α) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (w460993 _ (p.map fun x α => x α % Q α) _).trans
    (add_le_add (w512642 (w080701.Loc.v361912 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem w609340 {E : w131897 → σ → ZMod q} (h : w369767 E) :
    w682678.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => w842384 q := by
  classical
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := w772196 hq
  have hF : Measurable fun ω α => ((E ω α).val : ℤ) :=
    w208564 (h.1.comp fun e α => ((e α).val : ℤ))
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    map_measureReal_apply hF (measurableSet_singleton c), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, w738360 (Set.finite_Ico _ _)]
  by_cases hc : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · rw [Finset.prod_congr rfl fun α _ => if_pos (hc α)]
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        funext α
        simp
      · intro hE
        funext α
        simp only [hE, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (hc α).1 (hc α).2
    rw [e]
    have h2 := h.2 fun α => (c α : ZMod q)
    unfold v780494 at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast
    rw [one_div_pow]
  · push_neg at hc
    obtain ⟨α, hα⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (if_neg hα)]
    convert measureReal_empty (μ := w682678)
    refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← hω]
    show (0 : ℤ) ≤ ((E ω α).val : ℤ) ∧ ((E ω α).val : ℤ) < q
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (E ω α)⟩

theorem w199108 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → w131897 → ZMod q} (h : w369767 fun ω α => E α ω) :
    w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q) ≤
      v780494 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← w609340 h]
  refine (w634201 ((w080701.Loc.v361912 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun e α => ((e α).val : ℤ))).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  rw [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact hω (funext fun α => by
    show Z α ω % (q : ℤ) = ((E α ω).val : ℤ)
    rw [hc α, ZMod.val_intCast])

theorem w534442 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → w131897 → ZMod q,
    (w369767 fun ω α => E α ω) ∧ (v780494 fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q) := by
  obtain ⟨U, hU⟩ : ∃ U : w131897 → σ → ZMod q, w369767 U := by
    classical
    by_cases h1 : Fintype.card (σ → ZMod q) ≤ 1
    · have : Subsingleton (σ → ZMod q) := Fintype.card_le_one_iff_subsingleton.1 h1
      refine ⟨fun _ => 0, ⟨⟨∅, fun _ _ _ => rfl⟩, fun c => ?_⟩⟩
      have hc : Fintype.card (σ → ZMod q) = 1 := le_antisymm h1 Fintype.card_pos
      rw [hc, w080701.w063112.w147101 fun _ => Subsingleton.elim _ _]
      simp
    · push_neg at h1
      let n : v642603 := (Fintype.card (σ → ZMod q) - 2, 0)
      have hcard : Fintype.card (w080701.w063112.w934409 {n}) =
          Fintype.card (σ → ZMod q) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort ({n} : Finset v642603) (fun a => w855532.size a),
          Finset.prod_singleton]
        show Fintype.card (σ → ZMod q) - 2 + 2 = _
        omega
      let e := Fintype.equivOfCardEq hcard
      refine ⟨fun ω => e (w080701.w886509 {n} ω),
        ⟨(w080701.w063112.w977788 {n}).comp e, fun c => ?_⟩⟩
      have h2 := w080701.w063112.w629870 {n} (e.symm c)
      rw [map_measureReal_apply (w080701.w063112.w357407 _)
          (measurableSet_singleton _), hcard] at h2
      exact Eq.trans (congrArg w682678.real (Set.ext fun ω => e.eq_symm_apply.symm)) h2
  have w384715 : Loc fun ω α => ((U ω α).val : ℤ) := hU.1.comp fun e α => ((e α).val : ℤ)
  have w952638 : Loc fun ω α => Z α ω % (q : ℤ) := (w080701.Loc.v361912 l).comp fun x α => x α % (q : ℤ)
  obtain ⟨g, hg⟩ := w274642 w384715 w952638
  rw [w609340 hU, w215416] at hg
  refine ⟨fun α => w205776 g fun ω => U ω α, ⟨hU.1.w205776 g, fun c => ?_⟩,
    le_trans (w344807 fun ω hω => ?_) hg⟩
  · exact (w080701.w428642 g (hU.1.comp fun e => e = c)).trans (hU.2 c)
  · obtain ⟨α, hα⟩ := hω
    intro heq
    apply hα
    have h1 : ((U (g.1.symm ω) α).val : ℤ) = Z α ω % q := congrFun heq α
    show U (g.1.symm ω) α = (Z α ω : ZMod q)
    rw [← ZMod.intCast_mod (Z α ω) q, ← h1]
    simp

end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def w474792 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem w423247 [DecidableEq σ] {α γ : σ} (w713276 : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (w474792 α γ b c) := by
  obtain ⟨u, rfl⟩ := hb
  intro y
  refine ⟨Function.update y α (↑u⁻¹ * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · subst hδ
    simp [w474792, w713276.symm]
  · simp [w474792, Function.update_apply, hδ]

end Hom

variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem w877641 : ∀ᶠ p in R.w072617, p.2.Prime := by
  exact R.w450365.mono fun p hp => (Finset.mem_filter.1 hp).2

theorem w246135 {f g : ℕ × ℕ → ℝ} :
    f =O[R.w072617] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.w113581] fun p => g (p.1, p.2) := by
  have hr : Set.range (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) ∈ R.w072617 :=
    mem_of_superset w877641 fun p hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  have hm : Filter.map (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) R.w113581 = R.w072617 :=
    map_comap_of_mem hr
  have := isBigO_map (k := fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) (l := R.w113581)
    (f := f) (g := g)
  rw [hm] at this
  exact this

theorem w170398 {Z : σ → w453644} : R.w212643 Z ↔
    (fun p : ℕ × Nat.Primes => w514042 (w682678.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => w842384 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.w113581] fun p => 1 / R.J p.1 := by
  rw [w913560.w212643, w246135]
  simp only [w842384, Nat.cast_pow]

theorem w553156 : ∀ᶠ p in R.w113581, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.w195082 p.1) := by
  have hL : ∀ᶠ i in (R.U : Filter ℕ), (11 * R.n + 1 : ℝ) ≤ Real.log (R.J i) ∧ 1 ≤ R.J i :=
    ((Real.tendsto_log_atTop.comp w508728).eventually_ge_atTop _).and
      (w508728.eventually_ge_atTop 1)
  rw [R.w245861]
  filter_upwards [R.w450365, R.w887457.eventually hL] with p hw w065034 hP
  show R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ Real.exp (Real.log (R.J p.1) ^ 2)
  obtain ⟨w831488, w513829⟩ := w065034
  have hle := (R.w164950 hw w513829).2.2.1
  have w632629 : 0 < R.J p.1 := by linarith
  have hn : (0 : ℝ) ≤ R.n := Nat.cast_nonneg _
  have h2 : Real.log 2 ≤ Real.log (R.J p.1) := by
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : 0 < R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by positivity
  have w463900 : Real.log (R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n) ≤ Real.log (R.J p.1) ^ 2 := by
    rw [Real.log_mul w632629.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by
        push_cast
        gcongr
    _ ≤ _ := (Real.log_le_iff_le_exp hpos).1 w463900

theorem w997315 {z : ℕ → ℝ} (hz : R.w300071 z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.v860484 (w220534 Q))
    (h : R.v115716 (fun i => Real.log (Q i)) < R.v115716 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have w178129 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w508728
  have hsum := w178129.add hQ.w457222.1
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually_lt hz.v840176 h, w171240] with i hi w513829
  have w307765 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right w513829, ← Real.log_mul w513829.ne' w307765.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos w513829 w307765)).1 hi).le

theorem w266805 {u : v998482} (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w113581, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  rw [R.w245861]
  filter_upwards [R.w197660 u hu h0] with p hp hP
  show IsUnit ((u p.1 : ℤ) : ZMod (p.2 ^ R.n))
  have hpr : Prime ((p.2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hP
  obtain ⟨a, b, hab⟩ := ((Prime.coprime_iff_not_dvd hpr).2 hp).symm.pow_right (n := R.n)
  have e := congrArg (Int.cast : ℤ → ZMod (p.2 ^ R.n)) hab
  have hz : ((p.2 : ZMod (p.2 ^ R.n))) ^ R.n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at e
  rw [hz, mul_zero, add_zero] at e
  exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans e⟩

theorem w813058 [DecidableEq σ] [DecidableEq τ] {Z : σ → w453644} {E} (h : R.w648824 Z E) {Z' : τ → w453644}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.w113581, Function.Surjective (Φ p))
    (w512847 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.w648824 Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨h.1.mp (hΦ.mono fun p hs hU => ?_), ?_⟩
  · classical
    refine ⟨hU.1.comp (Φ p), fun c => ?_⟩
    have hcomp := w080701.w063112.w744597 hU.1 (fun x => Φ p x = c) (s := Finset.univ)
      fun _ => Finset.mem_univ _
    have w423081 : ∀ b, (Finset.univ.filter fun x => Φ p x = b).card =
        (Finset.univ.filter fun x => Φ p x = c).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (Φ p) (hs b) (hs c)
    have w446516 : Fintype.card (σ → ZMod ((p.2 : ℕ) ^ R.n)) =
        Fintype.card (τ → ZMod ((p.2 : ℕ) ^ R.n)) *
          (Finset.univ.filter fun x => Φ p x = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ p) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
      simp only [w423081, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < (Finset.univ.filter fun x => Φ p x = c).card := by
      obtain ⟨x, hx⟩ := hs c
      exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
    refine hcomp.trans ?_
    rw [Finset.sum_congr rfl fun x _ => hU.2 x, Finset.sum_const, nsmul_eq_mul, w446516]
    push_cast
    field_simp
    congr
  · refine (IsBigO.of_bound' (Eventually.of_forall fun p => ?_)).trans h.2
    rw [Real.norm_of_nonneg (w814336 _), Real.norm_of_nonneg (w814336 _)]
    refine w344807 fun ω hω => ?_
    obtain ⟨β, hβ⟩ := hω
    by_contra hc
    push_neg at hc
    apply hβ
    rw [← congrFun (w512847 p ω) β]
    exact congrFun (congrArg (Φ p) (funext hc)) β

end w357961.w075803.w016296
