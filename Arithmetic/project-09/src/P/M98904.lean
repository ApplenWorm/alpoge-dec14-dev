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
  have w513829 : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ w513829
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : w080701.w816080.w440245 ⌊R.J i ^ 10⌋₊ ⊆ R.w247121 i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.w247121 i).card :=
    (w080701.w816080.w104838 hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) w513829]

private theorem w564316 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.w247121 i).card :=
  (w508728.eventually_ge_atTop 1).and (R.w667439.filter_mono R.hU)

private theorem w188029 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.w247121 i).card := by
  filter_upwards [R.w564316] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem w265111 {i P : ℕ} (h : P ∈ R.w247121 i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem w566474 {A : Set (ℕ × ℕ)} : A ∈ R.w072617 ↔ Tendsto (R.v467792 A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def w782589 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.w247121 i).filter fun P => (i, P) ∉ A

private theorem w817147 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.w782589 A i ↔ P ∈ R.w247121 i ∧ (i, P) ∉ A := by
  simp [w782589]

private theorem w760232 (A : Set (ℕ × ℕ)) (i : ℕ) : R.v467792 A i = ((R.w782589 A i).card : ℝ) / (R.w247121 i).card := by
  rw [v467792, ← Set.ncard_coe_finset (R.w782589 A i)]
  simp only [← R.w817147, Finset.setOfPred_mem]

private theorem w147666 (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.v467792 A i := by
  unfold v467792
  positivity

private theorem w690801 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.w247121 i, (i, P) ∈ A) :
    A ∈ R.w072617 := by
  refine R.w566474.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have w779270 : R.w782589 A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.w817147.1 hP).2 (hi P (R.w817147.1 hP).1)
  simp [w760232, w779270]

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

theorem w887457 : Tendsto Prod.fst R.w072617 (R.U : Filter ℕ) := fun _ hS =>
  R.w690801 (mem_of_superset hS fun _ hi _ _ => hi)

theorem w150986 : Tendsto Prod.fst R.w113581 (R.U : Filter ℕ) := R.w887457.comp tendsto_comap

theorem w450365 : ∀ᶠ p in R.w072617, p.2 ∈ R.w247121 p.1 := R.w690801 (Eventually.of_forall fun _ _ hP => hP)

theorem w164950 {i P : ℕ} (h : P ∈ R.w247121 i) (w513829 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have w974735 : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.w265111 h, Nat.ceil_le.1 h1, w974735, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := w974735.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem w245861 {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.w113581, q p) ↔ ∀ᶠ p in R.w072617, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [w113581, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem w746752 (w757149 : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((w757149 i).card : ℝ) ≤ δ i * (R.w247121 i).card) :
    ∀ᶠ p in R.w072617, p.2 ∉ w757149 p.1 := by
  refine R.w566474.2 (squeeze_zero' (Eventually.of_forall (R.w147666 _)) ?_ hδ)
  filter_upwards [h, R.w188029] with i hi hpos
  rw [w760232, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.w817147.1 hP).2

private theorem w895883 (w757149 : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((w757149 i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.w072617, p.2 ∉ w757149 p.1 := by
  refine R.w746752 w757149 (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop w508728) ?_
  filter_upwards [h, R.w564316] with i hi w054873
  have w513829 : 0 < R.J i := zero_lt_one.trans_le w054873.1
  calc ((w757149 i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.w247121 i).card := mul_le_mul_of_nonneg_left w054873.2 (by positivity)

theorem w169341 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.w072617) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.w072617 := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, w531659⟩ := w859952 R.U R.hU (fun n i => R.v467792 (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.w566474.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.w247121 i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.w566474.2 (squeeze_zero' (Eventually.of_forall (R.w147666 _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [w531659] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [w760232, w760232]
    congr 3
    ext P
    simp +contextual [w817147]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem w177368 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.w247121 i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.w072617, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have w794032 := R.w895883 (fun i => (R.w247121 i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.w564316] with i hi w054873
    have w513829 : 0 < R.J i := zero_lt_one.trans_le w054873.1
    refine (w992336.w572500 _ (fun _ => R.w265111) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [w054873.1, by norm_num])
  filter_upwards [w794032, R.w450365] with p hp w054873
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨w054873, hlt⟩)

theorem w197660 (u : v998482) (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w072617, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have w794032 := R.w895883 (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.w564316] with i hi w713276 w054873
    refine (w992336.w267459 w713276 hi).trans ?_
    have w513829 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ w054873.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) w513829 (zero_le_one.trans w054873.1) (abs_nonneg C)])
  filter_upwards [w794032, R.w450365, R.w887457.eventually h0] with p hp w054873 w713276 hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.w265111 w054873, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 w713276⟩)

theorem w077154 (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.w113581, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.w247121 i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i w802658 hi
    refine le_trans (le_of_eq ?_) (hi ((R.w247121 i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.w265111]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (w802658 P)]
  refine R.w245861.2 ((R.w177368 g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem w042499 (u : v998482) (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w113581, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.w245861.2 ((R.w197660 u hu h0).mono fun _ hp _ => hp)

private theorem w390385 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.w072617) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.w566474.1 hS).eventually_le_const one_half_pos, R.w188029, R.w564316]
    with i hi hpos w054873
  rw [w760232, div_le_iff₀ hpos] at hi
  set T := R.w782589 {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.w247121 i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.w817147.2 ⟨hP, hn⟩)
  have hcard : ((R.w247121 i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [w054873.2]

private theorem w325182 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have w463900 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w508728
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop w508728
  refine Tendsto.congr' ?_ (by simpa using hconst.add (w463900.const_mul 10))
  filter_upwards [w508728.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem w617511 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [w508728.eventually_ge_atTop 1, w508728.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem w107259 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.w247121 i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617)
    (N : ℕ → ℕ) (hN : R.v860484 (w220534 N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.w072617 := by
    filter_upwards [hm, R.w197660 (w220534 N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have w313712 : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have w054873 : ∀ P ∈ S i, P ∈ R.w247121 i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have w463900 : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.w265111 (w054873 P hP)).pos) (R.w164950 (w054873 P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, w749115⟩ := w992336.w590250 (S i) (fun P hP => R.w265111 (w054873 P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL w463900 m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => w749115⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj w749115 using w313712
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have w000881 : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.w564316, R.w617511 m w, R.w390385 S hS] with i w513829 w080981 hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le w513829.1
    obtain ⟨h1, h2⟩ := w749115 i w513829.1 (w080981.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.w325182.const_sub w)
    tendsto_const_nhds (w000881.mono fun _ h => h.1) (w000881.mono fun _ h => h.2)

end w913560

end w357961.w075803
