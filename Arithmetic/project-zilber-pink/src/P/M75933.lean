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
private def v978183 (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem w027828 (J i : ℕ) : MeasurableSet (v978183 J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem w642519 {J i : ℕ} (w513829 : 0 < J) {q : ℝ × ℝ} (h : q ∈ v978183 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 w513829
  set d := (J : ℝ) * (q.1 - q.2)
  have w938749 : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem w500763 {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => v978183 J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := w642519 i.pos h
  obtain ⟨l, hl, hl'⟩ := w642519 i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | w265582
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem w748756 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ v978183 J i) {m : ℤ} (hm : m = w236253 R' (Q * J * (a + b) + 0)) :
    w236253 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      w236253 R (Q * -b + (i : ℕ) / J) := by
  have w513829 : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have w686030 : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg w686030 (sub_nonneg.2 a₂)) (mul_nonneg w686030 (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg w686030 (sub_nonneg.2 b₂)) (mul_nonneg w686030 (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, w650401]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 w513829.le, mul_nonneg pb.1 w513829.le,
      mul_nonneg pa.2 w513829.le, mul_nonneg pb.2 w513829.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one w513829).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [w650401 (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    w650401 (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [v978183, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] {Λ : w143928 K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem w924358.w710409 (H : w924358 α α' β β') : w560912.w880964 (α ⊞₂ β) (α' ⊞₂ β') ∧
    w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') α ∧ w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨w724054, w171893⟩ := H.w373843.w982359 H.w542027 H.w990904.1 H.w990904.2
  have par := fun z hz => (H.w373843.w584887 z).1 hz
  obtain ⟨o, sum⟩ := w903466.w710409 H.w373843 H.w542027 (par _ w724054) (par _ w171893)
  refine ⟨o, (w560912.w880964.w584887 o _).2 (sum _ (par _ w724054) ?_),
    (w560912.w880964.w584887 o _).2 (sum _ (par _ w171893) ?_)⟩
  exacts [(H.w542027.w584887 _).1 H.w542027.w472739, (H.w542027.w584887 _).1 H.w542027.w190929]
omit [Infinite K] in
theorem w924358.w720205 (H : w924358 α α' β β') {κ θ R e}
    (he : w924841 (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    w560912.w746031 e.z e.z' (w231339 p H.w542027 j τ ϱ).z ∧ w560912.w746031 e.z e.z' (w231339 p H.w542027 j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.w710409
  obtain ⟨c, c'⟩ := (w842200 p H.w542027 j τ ϱ).w355681 o k k'
  exact ⟨he.w990904 c, he.w990904 c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : w560912.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def v651521 (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem w229950 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (v651521 a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem w210680 (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (v651521 a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (v651521 a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [v651521, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, v651521 a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [v651521, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (w229950 ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem w640402 (H : w924358 α α' β β') (hβ : w560912.w880964 β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : w628217 Λ M) (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : w904492.v174840 M}
    (he : w924841 (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : w352155 e c fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    w919496.v560712 ((ξ.w467236 j s c).step t) ((ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (v651521 a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' v978183 J i) := by
  set cs := fun m : ℤ => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ w370625 e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have w049053 : ∀ m, (k m).natAbs ≤ (w370625 e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ w370625 e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have w484959 := fun m : ℤ => H.w720205 (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := w177112 e (fun m => w248739 (cs m) (k m))
    (fun m => add_le_add (w842200 p H.w542027 j _ ϱ).range.le (w049053 m))
    fun m => w005343 (w484959 m) _
  rw [← w277757 j s hc hc' ξ (fun t => he.w990904 (hξ t)) w484959]
  have w343938 : ∀ x, w236253 (2 * J * (ϱ * p ^ j)) x ∈ w370625 e := fun x => by
    rw [w370625, he.range]; exact w350243 _ x
  have lv := hc'.w441847 (he.w441847 (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => w343938 _) fun m => ((w842200 p H.w542027 j _ ϱ).w441847 ha ha').shift (k m)
  have w517423 := (w842200 p hβ j ((i : ℕ) / J) ϱ).w441847 hb' (by simpa only [neg_neg] using hb)
  refine lv.w579330 w517423 ((w229950 (Φ.w766448 ha) (Φ.w766448 hb) ϱ).union
    ((w027828 J i).preimage (by have := Φ.w766448 ha; have := Φ.w766448 hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [v651521, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, w343938, ite_true]; push_cast
  exact w748756 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem v173848 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem w522309 (hM : M.v296260 = 1) (H : w924358 α α' β β') (hβ : w560912.w880964 β' β)
    (ξ : w628217 Λ M) (hξ : ∀ t, w560912.w746031 (α ⊞₂ β) (α' ⊞₂ β') (ξ.v892529 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w150348 J : ℕ, 0 < J ∧ ∀ ϱ ≥ w150348, ∀ j, ∃ (e : w904492.v174840 M) (c : Fin J → w904492.v174840 M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ w924841 (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, w352155 e (c i) fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.w467236 j s (c i)) (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : w560912.w469112 (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.w373843, H.w542027], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.w373843.w472739, H.w373843.w190929⟩,
      H.w373843.w982359 H.w542027 H.w990904.1 H.w990904.2, H.w990904,
      ⟨H.w542027.w472739, H.w542027.w190929⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.w222637
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((w560912.w829514 ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have w807303 : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, w513829⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) w513829
  obtain ⟨w150348, w970925⟩ := eventually_atTop.1 ((w210680 (ν := ν) (Φ.w766448 ha)
    (Φ.w766448 hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨w150348, J, Nat.cast_pos.1 hJ₀, fun ϱ w041845 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := w744628 H.w710409.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => w177112 e
    (fun m => w231339 p H.w542027 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (w842200 p H.w542027 j _ ϱ).range.le) fun m => H.w720205 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    v978183 J i
  have w734432 : ∀ i, MeasurableSet (B i) := fun i =>
    (w027828 J i).preimage (by have := Φ.w766448 ha; have := Φ.w766448 hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => w734432 i) fun i _ i' _ ne => (w500763 ne).preimage _
    rwa [Φ.w571808, show v296260 (M.Sub Unit) = 1 from hM] at this
  have w038678 : ∀ i, dist (ξ.w467236 j s (c i)) (ξ.w467236 j s (w231339 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := w560912.w074529 (w640402 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [w560912.w469328 (ξ.w393389 j s _), w560912.w469328 (ξ.w393389 j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (v651521 (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (w970925 ϱ w041845) _)
    have r := (v173848 measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => w038678 i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at w513829; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left w807303 hJ₀.le]
end w357961.w080701
