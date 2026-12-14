module

public import P.M31496
public import P.M95519
import P.M77897
import P.M11882
import P.M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560912
open w903466
variable {L : Type*} [w694147 L] {T K : L} {x : w560912 L} {c : ℝ}

theorem w493756 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    w530770 (v777704 T) x - w530770 (v777704 K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : v163401 K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [w747297 ha]; exact le_top
    · rw [w185575 ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := w132437 le
  rwa [w382896, w727818] at mean

theorem w780691 (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ w530770 (v777704 T) x - w530770 (v777704 K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ v163401 K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [w747297 ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [w185575 ha]; exact bot_le
  have mean := w132437 le
  rwa [w382896, w727818] at mean

private theorem w308855 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (v777704 T).step a ⊓ (v777704 K).step b ≤ (v777704 (T ⊔ K)).step a ⊓ (v777704 (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((v777704 T).anti h)).trans ?_)
  · simp only [w340612]
    split_ifs <;> simp
  · simp only [w340612]
    split_ifs <;> simp

theorem w704797 (T K : L) : v777704 T ⊞₂ v777704 K = v777704 (T ⊔ K) ⊞₂ v777704 (T ⊓ K) := by
  refine w192795 (fun c => ?_) ?_
  · rw [w823686, w823686]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (w308855 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact w308855 K T h
  · simp only [w115079, w489059, w919496.w391512, le_refl]

theorem w486757 (x y : w560912 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  w570824 x y a b

end w357961.w560912

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

theorem w039234 : w357961.v296260 S.w226473 = 1 :=
  tendsto_nhds_unique S.w664113.w702817 (by simpa only [w352097.w136977] using tendsto_const_nhds)

private theorem w309114 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.w831028 y i) (S.w831028 y' i) = dist (y i) (y' i) / S.lam i := by
  rw [w831028, w831028, w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem w103157 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    w903466.w530770 (S.w831028 y i) (S.w831028 y' i) = w903466.w530770 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [w831028, w831028, w126598, w659468, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem w367937 (y : ℕ → S.A.M.F) (i : ℕ) : (S.w831028 y i).v463997 = (y i).v463997 / S.lam i := by
  rw [w831028, w560912.w064075, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem w223567 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.w831028 y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [w831028, w560912.w927538 ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem w757214 {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    w560912.w307669 R.U (S.w831028 y) := by
  refine .v415705 (a + 1) ?_
  filter_upwards [h, S.w582702] with i hi h₁
  refine ((hi.w694196.smul _).mono ?_).w630759
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem v208099.w615437 (h : S.v208099 y x.1) : w560912.w307669 R.U (S.w831028 y) := by
  refine .v886026 fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, w501155⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.w831028 y', w757214 w501155, ?_⟩
  simp only [w309114]
  exact (h.w844922 rep).eventually_le_const close

theorem v208099.w410940 (h : S.v208099 y x.1) : w560912.w307669 R.U (S.w831028 y) ∧ S.w664113.v054060 (S.w831028 y) = S.v602423 x := by
  refine ⟨h.w615437, dist_eq_zero.1 ?_⟩
  have lim := S.w664113.w844922 h.w615437 (v208099.w615437 (S.w851747 x))
  simp only [w309114] at lim
  exact (tendsto_nhds_unique lim (h.w844922 (S.w851747 x))).trans (dist_self _)

theorem w626664 : w407354 S.v602423 := by
  refine ⟨fun x z => ?_⟩
  have lim := S.w664113.w826453 (v208099.w615437 (S.w851747 x)) (v208099.w615437 (S.w851747 z))
  simp only [w103157] at lim
  exact tendsto_nhds_unique lim (v208099.w826453 (S.w851747 x) (S.w851747 z))

theorem w203695 (x : S.X) : (S.v602423 x).v463997 = 0 := by
  have lim := S.w664113.w557434 (v208099.w615437 (S.w851747 x))
  simp only [w367937] at lim
  exact tendsto_nhds_unique lim (S.w851747 x).1.mean.tendsto_div_nhds_zero

theorem w624309 : Function.Injective S.v602423 := fun x z h =>
  dist_eq_zero.1 (by rw [← w626664.v851367, h, dist_self])

private theorem w566827 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.v500975 T ≤ S.v500975 T' :=
  S.w664113.w595163.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (w644840 hi).symm))

theorem v208099.w239747 (h : S.v208099 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.v500975 (fun i => (y i).step (b i)) ≤ (S.v602423 x).step β := by
  rw [← h.w410940.2, S.w664113.w269943 h.w615437]
  refine le_iInf₂ fun c hc => w566827 ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.w582702] with i hi h₁
  rw [w223567 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem v208099.w641944 (h : S.v208099 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.v602423 x).step β ≤ S.v500975 fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.w410940.2, S.w664113.w269943 h.w615437]
  refine (iInf₂_le c hc').trans (w566827 ?_)
  filter_upwards [hb.eventually_le_const hc, S.w582702] with i hi h₁
  rw [w223567 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem w623283 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.w378891.atTop_mul_atTop₀ w913560.w508728).eventually_ge_atTop c

private theorem w193074.w117375 (h : S.w193074 T) (h' : S.w193074 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', w623283 (S := S) 4] with i hi hi' four
  have main := S.d.v281426 (h.word i) (h'.word i)
  have w316019 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem w193074.v479243 (h : S.w193074 T) (h' : S.w193074 T') : S.w193074 (T ⊔ T') :=
  ⟨fun i => v746865.w842092 (h.word i) (h'.word i), (h.w117375 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (v746865.w067405 (h.word i) (h'.word i))))⟩

theorem w193074.v467638 (h : S.w193074 T) (h' : S.w193074 T') : S.w193074 (T ⊓ T') :=
  ⟨fun i => v746865.w067405 (h.word i) (h'.word i), (h.w117375 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (v746865.w842092 (h.word i) (h'.word i))))⟩

private theorem w193074.w043544 (h : S.w193074 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem w193074.w239244 (h : S.w193074 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.v201174 T)) := by
  obtain ⟨C, hC⟩ := h.w043544
  refine w329950 R.U (C := C) ?_
  filter_upwards [hC, w623283 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem w211319 (U : S.A.M.Sub Unit) : w904492.w327685 (w560912.v777704 U) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by simp), w560912.w768250 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [w560912.w340612, low, high]

private theorem w270036 (T : S.w599178) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ w322504.w553964 (T i) := w694147.w919790 (T i)
  have h₁ : w322504.w553964 (T i) ≤ 1 := (w694147.w021539 (T i)).trans_eq (w352097.w136977 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem w240256 (T : S.w599178) (i : ℕ) : w904492.w327685 (S.w934158 T i) (S.lam i) := by
  have w501155 := (w211319 (T i)).smul (S.lam i)
  have shift := w270036 T i
  refine ⟨?_, ?_, w501155.w694196.high _ ?_⟩
  · simpa only [w934158, Int.cast_neg] using (w501155.v933416 (-⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋)).1
  · rw [w934158, w560912.w328518, w560912.v050755, w560912.w994537]
    split_ifs
    · exact w560912.w747297 (by linarith [shift.2])
    · exact w560912.w810909 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem w794470 (T : S.w599178) (i : ℕ) : (S.w934158 T i).v463997 = Int.fract (S.lam i * w322504.w553964 (T i)) := by
  rw [w934158, w560912.w669734, w560912.w064075, w560912.w489059, w352097.w136977, Int.fract, w322504.w230914,
    NNReal.coe_natCast]
  ring

private theorem w558123 (T : S.w599178) (i : ℕ) : S.d.D (S.w934158 T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [w934158, S.d.w179796, S.d.w086212, NNReal.coe_natCast, mul_neg]

private theorem w193074.w182637 (h : S.w193074 T) : S.w668408 (S.w934158 T) := by
  refine ⟨fun i => ((v746865.w152852.v777704 (h.word i)).smul _).v933416 _, ⟨S.lam, w240256 T, w352097.w503979 S⟩,
    w352097.w118561 S (w352097.w815415 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [w794470, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.w043544
    refine .of_bound C ?_
    filter_upwards [hC, w352097.w627796 S] with i hi pos
    rw [w558123, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem w193074.w616572 (h : S.w193074 T) : S.v208099 (S.w934158 T) (S.v510590 T).1 := by
  obtain ⟨w, hw⟩ := h.w182637.v153612 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (w240256 T i).w694196.w847700 (Nat.cast_nonneg _) (w352097.w136977 S.A).le⟩
  have bdd : w ∈ S.w083006 1 := ⟨_, hw, .of_forall fun i => by simpa using w240256 T i⟩
  have ex : ∃ x : S.X, S.v208099 (S.w934158 T) x.1 := ⟨⟨w, w083006.w050328 bdd⟩, hw⟩
  rw [v510590, dite_eq_left ex]
  exact ex.choose_spec

theorem w193074.w434312 (h : S.w193074 T) : S.ht (S.w934158 T) = -S.v201174 T := by
  refine w364654 (h.w239244.neg.congr' ?_)
  filter_upwards [S.w582702] with i h₁
  rw [w558123, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem w193074.w316984 (h : S.w193074 T) : S.D (S.v510590 T) ≤ -S.v201174 T := (S.w579976 h.w616572).trans_eq h.w434312

private theorem w737993 (T : S.w599178) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.w831028 (S.w934158 T) i =
    (w560912.v777704 (T i)).v933416 (-(((⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine w560912.ext (funext fun a => ?_)
  rw [w223567 _ hi, w934158, w560912.w328518, w560912.w328518, w560912.w927538 ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem w771744 (T : S.w599178) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.v500975 T))) := by
  have small := w352097.w815415 S (f := fun i => Int.fract (S.lam i * w322504.w553964 (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.w664113.w466224 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.w582702] with i h₁
  rw [Int.fract, w322504.w230914]
  field_simp
  ring

theorem w193074.w243705 (h : S.w193074 T) : S.v602423 (S.v510590 T) = (w560912.v777704 (S.v500975 T)).w219048 := by
  rw [← h.w616572.w410940.2, S.w664113.w369019 (S.w582702.mono fun _ => w737993 T),
    (S.w664113.w572234 (S.w664113.w071204 T).1 (w771744 T).neg).2, (S.w664113.w071204 T).2, w560912.w219048,
    w560912.w489059]

theorem w193074.w792025 (h : S.w193074 T) (x : S.X) : w593988.w530770 (S.v510590 T) x = w903466.w530770 (w560912.v777704 (S.v500975 T)) (S.v602423 x) := by
  rw [← w626664.w530770, h.w243705, w560912.w219048, w560912.w129695, w203695, mul_zero, add_zero]

theorem w193074.w540737 (h : S.w193074 T) (h' : S.w193074 T') : dist (S.v510590 T) (S.v510590 T') ^ 2 ≤ v560712 (S.v500975 T) (S.v500975 T') := by
  rw [← w626664.v851367, h.w243705, h'.w243705, ← w560912.w403311]
  exact pow_le_pow_left₀ dist_nonneg (w560912.w473092 w039234 _ _) 2

private theorem w235173 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

theorem w193074.w782059 (h : S.w193074 T) (h' : S.w193074 T') :
    (S.v510590 T ⊞ S.v510590 T' : S.X) = S.v510590 (T ⊔ T') ⊞ S.v510590 (T ⊓ T') := by
  refine w624309 ?_
  rw [w626664.box, w626664.box, h.w243705, h'.w243705, (h.v479243 h').w243705, (h.v467638 h').w243705, w235173, w235173,
    S.w620613, S.w341674, w560912.w704797]

end v232698
end w357961.w075803
