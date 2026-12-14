module

public import P.M79976
public import P.M62258

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
open Set

private def v978183 (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem w027828 (J i : ℕ) : MeasurableSet (v978183 J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem w642519 {J i : ℕ} (w513829 : 0 < J) {q : ℝ × ℝ} (h : q ∈ v978183 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 w513829
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have w445233 : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, w445233]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem w500763 {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => v978183 J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := w642519 i.pos h
  obtain ⟨k', h₃, h₄⟩ := w642519 i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem w748756 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ v978183 J i) {m : ℤ}
    (hm : m = w236253 R' (Q * J * (a + b) + 0)) :
    w236253 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      w236253 R (Q * -b + (i : ℕ) / J) := by
  have w513829 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos w513829, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, w650401 hV] at hm
  rw [w650401 (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    w650401 (bound (by rwa [abs_neg]) (by positivity) ((div_le_one w513829).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] {Λ : w143928 K} {α α' β β' : M.F}

omit [Infinite K] in
theorem w924358.w710409 (H : w924358 α α' β β') : w560912.w880964 (α ⊞₂ β) (α' ⊞₂ β') ∧ w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') α ∧
    w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.w373843.w982359 H.w542027 H.w990904.1 H.w990904.2
  have k₁ := (H.w373843.w584887 _).1 k.1
  have k₂ := (H.w373843.w584887 _).1 k.2
  obtain ⟨o, par⟩ := w903466.w710409 H.w373843 H.w542027 k₁ k₂
  exact ⟨o, (w560912.w880964.w584887 o _).2 (par _ k₁ ((H.w542027.w584887 _).1 H.w542027.w472739)),
    (w560912.w880964.w584887 o _).2 (par _ k₂ ((H.w542027.w584887 _).1 H.w542027.w190929))⟩

omit [Infinite K] in
theorem w924358.w720205 (H : w924358 α α' β β') {κ θ R e} (he : w924841 (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    w560912.w746031 e.z e.z' (w231339 p H.w542027 j τ ϱ).z ∧ w560912.w746031 e.z e.z' (w231339 p H.w542027 j τ ϱ).z' :=
  (w842200 p H.w542027 j τ ϱ).w355681 e.w224517 (he.w990904 H.w710409.2.1) (he.w990904 H.w710409.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : w560912.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def v651521 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem w229950 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (v651521 a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem w210680 (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (v651521 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (v651521 a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (w229950 ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, v651521 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem w640402 (H : w924358 α α' β β') (hβ : w560912.w880964 β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : w628217 Λ M)
    (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : w904492.v174840 M} (he : w924841 (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : w352155 e c fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    w919496.v560712 ((ξ.w467236 j s c).step t) ((ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (v651521 a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' v978183 J i) := by
  have w845128 := Φ.w766448 ha
  have w841755 := Φ.w766448 hb
  let k : ℤ → ℤ := fun m => if m ∈ w370625 e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := w177112 (R := ϱ * p ^ j + (w370625 e).sup fun m => (k m).natAbs) e
    (fun m => w248739 (w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (w842200 p H.w542027 j _ ϱ).range.le (by
      by_cases hm : m ∈ w370625 e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => w005343 (H.w720205 he j _ ϱ) _
  rw [← w277757 j s hc hc' ξ (fun t => he.w990904 (hξ t)) fun m => H.w720205 he j _ ϱ]
  have w441847 := he.w441847 (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, w236253 (2 * J * (ϱ * p ^ j)) x ∈ w370625 e := fun x => by
    rw [w370625, he.range]
    exact w350243 _ x
  refine (hc'.w441847 w441847 (fun ω => mem _) fun m => ((w842200 p H.w542027 j _ ϱ).w441847 ha ha').shift (k m)).w579330
    ((w842200 p hβ j _ ϱ).w441847 hb' (by simpa only [neg_neg] using hb))
    ((w229950 w845128 w841755 ϱ).union ((w027828 J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [v651521, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact w748756 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem v173848 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem w522309 (hM : M.v296260 = 1) (H : w924358 α α' β β') (hβ : w560912.w880964 β' β) (ξ : w628217 Λ M)
    (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ w150348 J : ℕ, 0 < J ∧ ∀ ϱ ≥ w150348, ∀ j, ∃ (e : w904492.v174840 M) (c : Fin J → w904492.v174840 M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      w924841 (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, w352155 e (c i) fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.w467236 j s (c i)) (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.w373843.w982359 H.w542027 H.w990904.1 H.w990904.2
  have comm : w560912.w469112 (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.w373843, H.w542027], fun i j => by
      cases i <;> cases j
      exacts [⟨H.w373843.w472739, H.w373843.w190929⟩, swap, H.w990904, ⟨H.w542027.w472739, H.w542027.w190929⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.w222637
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((w560912.w829514 ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, w807303⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, w513829⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) w513829
  obtain ⟨w150348, w970925⟩ := eventually_atTop.1
    ((w210680 (ν := ν) (Φ.w766448 ha) (Φ.w766448 hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨w150348, J, Nat.cast_pos.1 hJ₀, fun ϱ w041845 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := w744628 H.w710409.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => w177112 e
    (fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (w842200 p H.w542027 j _ ϱ).range.le)
    fun m => H.w720205 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' v978183 J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have w845128 := Φ.w766448 ha
    have w841755 := Φ.w766448 hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (w027828 J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (w500763 ne).preimage _
    rwa [Φ.w571808, show v296260 (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.w467236 j s (c i)) (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := w560912.w074529 (w640402 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [w560912.w469328 (ξ.w393389 j s _), w560912.w469328 (ξ.w393389 j s _), ← hB] at h₁
    have h₂ : ν.real (v651521 (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (w970925 ϱ w041845) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := v173848 (measureReal_nonneg (μ := ν) (s := v651521 (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at w513829
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left w807303 hJ₀.le]

end w357961.w080701
