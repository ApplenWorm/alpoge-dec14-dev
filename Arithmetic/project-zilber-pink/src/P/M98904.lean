module

public import P.M60024
import P.M95557
import P.M23878
import P.M58324

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w913560
variable (R : w913560)

theorem w667439 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.w247121 i).card := by
  filter_upwards [R.w513829.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ1 : (1 : ℝ) ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  set n := ⌊R.J i ^ 10⌋₊
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hJ1
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by linarith)
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsub : w080701.w816080.w440245 n ⊆ R.w247121 i := by
    intro P hP
    simp only [w080701.w816080.w440245, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have w004267 := w080701.w816080.w104838 (n := n) hi (by linarith)
  have hc : ((w080701.w816080.w440245 n).card : ℝ) ≤ (R.w247121 i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h0 : 0 ≤ R.J i ^ 9 := pow_nonneg (by linarith) _
  linarith

private theorem w564316 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.w247121 i).card :=
  Filter.Eventually.and (R.hU (R.w513829.eventually_ge_atTop 1)) (R.hU R.w667439)

private theorem w188029 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.w247121 i).card :=
  R.w564316.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

private theorem w265111 {i P : ℕ} (h : P ∈ R.w247121 i) : P.Prime :=
  (Finset.mem_filter.1 h).2

private theorem w566474 {A : Set (ℕ × ℕ)} :
    A ∈ R.w072617 ↔ Tendsto (R.v467792 A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def w782589 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.w247121 i).filter fun P => (i, P) ∉ A

private theorem w817147 {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.w782589 A i ↔ P ∈ R.w247121 i ∧ (i, P) ∉ A := by
  classical
  simp [w782589]

private theorem w760232 (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.v467792 A i = ((R.w782589 A i).card : ℝ) / (R.w247121 i).card := by
  have e : ({P | P ∈ R.w247121 i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.w782589 A i) := by
    ext P
    simp [w817147]
  rw [v467792, e, Set.ncard_coe_finset]

private theorem w147666 (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.v467792 A i := by
  unfold v467792
  positivity

private theorem w690801 {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.w247121 i, (i, P) ∈ A) : A ∈ R.w072617 := by
  refine R.w566474.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [w760232, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.w817147.1 hP).2 (hi P (R.w817147.1 hP).1))]
  simp

instance : R.w072617.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.v467792 ∅) (R.U : Filter ℕ) (𝓝 0) := R.w566474.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.v467792 ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.w188029.mono fun i hi => ?_)
    have w779270 : R.w782589 ∅ i = R.w247121 i := Finset.ext fun P => by simp [w817147]
    rw [w760232, w779270, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.w113581.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.w072617 :=
    R.w690801 (Eventually.of_forall fun _ _ hP => R.w265111 hP)
  obtain ⟨p, w840784, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), w840784⟩

theorem w887457 : Tendsto Prod.fst R.w072617 (R.U : Filter ℕ) :=
  fun _ hS => R.w690801 (Eventually.mono hS fun _ hi _ _ => hi)

theorem w150986 : Tendsto Prod.fst R.w113581 (R.U : Filter ℕ) :=
  R.w887457.comp tendsto_comap

theorem w450365 : ∀ᶠ p in R.w072617, p.2 ∈ R.w247121 p.1 :=
  R.w690801 (Eventually.of_forall fun _ _ hP => hP)

theorem w164950 {i P : ℕ} (h : P ∈ R.w247121 i) (w513829 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨hI, hP⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hhi : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨hP, Nat.ceil_le.1 h1, hhi, ?_⟩
  have := Nat.le_ceil (R.J i ^ 10)
  exact_mod_cast (hhi.trans (by simp [P₀]; linarith) : (P : ℝ) ≤ 2 * (R.P₀ i : ℝ))

theorem w245861 {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.w113581, q p) ↔ ∀ᶠ p in R.w072617, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

theorem w746752 (w757149 : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((w757149 i).card : ℝ) ≤ δ i * (R.w247121 i).card) :
    ∀ᶠ p in R.w072617, p.2 ∉ w757149 p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.w147666 _)) ?_ hδ
  filter_upwards [h, R.w188029] with i hi hpos
  rw [w760232, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.w817147.1 hP).2

private theorem w895883 (w757149 : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((w757149 i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.w072617, p.2 ∉ w757149 p.1 := by
  refine R.w746752 w757149 (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.w513829.mono_left R.hU)) ?_
  filter_upwards [h, R.w564316] with i hi ⟨w513829, hc⟩
  have w632629 : 0 < R.J i := by linarith
  calc ((w757149 i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem w169341 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.w072617) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => {p | ∀ k ≤ n, p ∈ A k}
  have hB : ∀ n, B n ∈ R.w072617 := fun n =>
    (eventually_all_finite (Set.finite_le_nat n)).2 fun k _ => hA k
  obtain ⟨m, hm, hdiag⟩ := w859952 R.U R.hU (fun n i => R.v467792 (B n) i ≤ 1 / (n + 1))
    fun n => (R.w566474.1 (hB n)).eventually (ge_mem_nhds (by positivity))
  refine ⟨fun i => (R.w247121 i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _,
    R.w566474.2 ?_, fun k => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall (R.w147666 _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
    refine hdiag.mono fun i hi => le_of_eq_of_le ?_ (hi (m i) le_rfl)
    unfold v467792
    congr 3
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    tauto
  · filter_upwards [hm.eventually_ge_atTop k] with i hi P hP
    exact (Finset.mem_filter.1 hP).2 k hi

theorem w177368 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.w247121 i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.w072617, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let w757149 : ℕ → Finset ℕ := fun i => (R.w247121 i).filter fun P => 1 / R.J i ^ 2 < f i P
  have w794032 := R.w895883 w757149 (C := 2) (by norm_num) ?_
  · filter_upwards [w794032, R.w450365] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.w564316] with i hi ⟨w513829, _⟩
  have w632629 : 0 < R.J i := by linarith
  have hc := w992336.w572500 (R.w247121 i) (fun P hP => R.w265111 hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ w513829 (by norm_num : 6 ≤ 8)]

theorem w197660 (u : v998482) (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w072617, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have w794032 := R.w895883 (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|)
    (by positivity) ?_
  · filter_upwards [w794032, R.w450365, R.w887457.eventually h0] with p h1 h2 h3 hd
    exact h1 (Nat.mem_primeFactors.2 ⟨R.w265111 h2, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 h3⟩)
  filter_upwards [hC, h0, R.w564316] with i hi hu0 ⟨w513829, _⟩
  have hc := w992336.w267459 hu0 hi
  have w376869 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ w513829 (by norm_num)
  nlinarith [le_abs_self C, abs_nonneg C]

theorem w077154 (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.w113581, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.w177368 g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.w245861.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i w802658 hi
  refine le_of_eq_of_le ?_ (hi ((R.w247121 i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.w265111 hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (w802658 _)

theorem w042499 (u : v998482) (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w113581, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.w245861.2 ((R.w197660 u hu h0).mono fun _ hp _ => hp)

private theorem w390385 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.w072617) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [R.w566474.1 hS |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.w564316, R.w188029] with i hi ⟨_, hc⟩ hpos
  rw [w760232, div_le_iff₀ hpos] at hi
  have hsub : R.w247121 i ⊆ S i ∪ R.w782589 {p | p.2 ∈ S p.1} i := fun P hP => by
    by_cases hS : P ∈ S i
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (R.w817147.2 ⟨hP, hS⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : ((R.w247121 i).card : ℝ) ≤ (S i).card + (R.w782589 {p | p.2 ∈ S p.1} i).card := by
    exact_mod_cast this
  linarith

private theorem w325182 :
    Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have w513829 := R.w513829.mono_left R.hU
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w513829
  have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop w513829
  have := h2.add (h1.const_mul 10)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((w513829.eventually_gt_atTop 0).mono fun i hi => ?_)
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp
  push_cast
  ring

private theorem w617511 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [(R.w513829.mono_left R.hU).eventually_ge_atTop (max 1 (200 * m * (2 * |w| + 1)))]
    with i hi
  have hJ1 : 1 ≤ R.J i := (le_max_left _ _).trans hi
  have e2 : 200 * (m * (2 * |w| + 1)) ≤ R.J i ^ 8 := by
    linarith [le_max_right 1 (200 * m * (2 * |w| + 1)), le_self_pow₀ hJ1 (by norm_num : 8 ≠ 0)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have w632629 : 0 ≤ R.J i := by linarith
  linarith [mul_le_mul_of_nonneg_left e2 w632629, mul_le_mul_of_nonneg_left hJ1 hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self w) w632629) hm]

theorem w107259 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.w247121 i)
    (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617) (N : ℕ → ℕ) (hN : R.v860484 (w220534 N))
    (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧
      (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧
      ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.w072617 := by
    have w595136 : ∀ᶠ i in (R.U : Filter ℕ), w220534 N i ≠ 0 :=
      Eventually.of_forall fun i => Int.natCast_ne_zero.2 (h0 i).ne'
    filter_upwards [hm, R.w197660 (w220534 N) hN w595136] with p h1 h2
    exact Finset.mem_filter.2 ⟨h1, fun hd => h2 (Int.natCast_dvd_natCast.2 hd)⟩
  have key : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧
      (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card →
        ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ)
          ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hc : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have w054873 : ∀ P ∈ S i, P ∈ R.w247121 i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hc.1])
      obtain ⟨B, hB1, w347809, w789047⟩ := w992336.w590250 (S i)
        (fun P hP => R.w265111 (w054873 P hP)) (by nlinarith [hc.1]) hL
        (fun P hP => Real.log_le_log (by exact_mod_cast (R.w265111 (w054873 P hP)).pos)
          (R.w164950 (w054873 P hP) hc.1).2.2.1) m hc.2
      exact ⟨B, hB1, w347809, fun _ => w789047⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (hc h).elim⟩
  choose B hB1 w347809 w789047 using key
  refine ⟨fun b i => B i b, fun b i => (hB1 i b).trans (Finset.filter_subset _ _), w347809,
    fun b i P hP => (Finset.mem_filter.1 (hB1 i b hP)).2, fun b => ?_⟩
  have w000881 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card := by
    filter_upwards [R.w564316, R.w390385 S hS, R.w617511 m w] with i h1 h2 h3
    exact ⟨h1.1, h3.trans h2⟩
  have hlo : Tendsto (fun i => w - L i / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub R.w325182
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [w000881] with i hi
    have w632629 : 0 < R.J i := by linarith [hi.1]
    rw [le_div_iff₀ w632629, sub_mul, div_mul_cancel₀ _ w632629.ne']
    linarith [(w789047 i hi b).1]
  · filter_upwards [w000881] with i hi
    exact (div_le_iff₀ (by linarith [hi.1])).2 (w789047 i hi b).2

end w913560

end w357961.w075803
