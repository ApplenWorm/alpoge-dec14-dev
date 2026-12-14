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
  haveI := Fact.mk h
  rw [← w382896 K T x, ← show v296260 (Set.Icc K T) = val T - val K from w694147.w044361 ⊤,
      ← w727818]
  refine w132437 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [w747297 ha]
    exact le_top
  · rw [w185575 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem w780691 (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ w530770 (v777704 T) x - w530770 (v777704 K) x := by
  haveI := Fact.mk h
  rw [← w382896 K T x, ← show v296260 (Set.Icc K T) = val T - val K from w694147.w044361 ⊤,
      ← w727818]
  refine w132437 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [w747297 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [w185575 ha]
    exact bot_le
private theorem w308855 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (v777704 T).step a ⊓ (v777704 K).step b ≤ (v777704 (T ⊔ K)).step a ⊓ (v777704 (T ⊓ K)).step b := by
  simp only [w340612]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem w704797 (T K : L) : v777704 T ⊞₂ v777704 K = v777704 (T ⊔ K) ⊞₂ v777704 (T ⊓ K) := by
  refine w044329 (fun a b => ?_) (by simp only [w115079, w489059, w919496.w391512,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (w308855 T K hab).trans (w570824 _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (w308855 K T hab).trans (w570824 _ _ b a)
theorem w486757 (x y : w560912 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  w570824 x y a b
end w357961.w560912

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

theorem w039234 : w357961.v296260 S.w226473 = 1 :=
  tendsto_nhds_unique S.w664113.w702817 (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem w103157 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    w903466.w530770 (S.w831028 y i) (S.w831028 y' i) = w903466.w530770 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [w831028, w831028, w903466.w335579, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem w223567 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.w831028 y i).step a = (y i).step (a * S.lam i) := by
  rw [w831028, w560912.w927538 (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem v208099.w615437 (h : S.v208099 y x.1) : w560912.w307669 R.U (S.w831028 y) := by
  refine w560912.w307669.v886026 fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.w831028 y', w560912.w307669.v415705 (a + 1) ?_, ?_⟩
  · filter_upwards [hb, w352097.w582702 S] with i hi hl
    refine w560912.v804745.w630759 ((hi.w694196.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.w844922 h').eventually_lt_const hd] with i hi
    rw [w831028, w831028, w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem v208099.w410940 (h : S.v208099 y x.1) :
    w560912.w307669 R.U (S.w831028 y) ∧ S.w664113.v054060 (S.w831028 y) = S.v602423 x := by
  refine ⟨v208099.w615437 h, ?_⟩
  have hr := S.w851747 x
  rw [v602423, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.w664113.w844922 (v208099.w615437 h) (v208099.w615437 hr)) ?_
  simpa only [w831028, w831028, w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.w844922 hr
theorem w626664 : w407354 S.v602423 :=
  ⟨fun x z => show _ = w903466.w530770 x.1 z.1 from tendsto_nhds_unique
    (S.w664113.w826453 (v208099.w615437 (S.w851747 x)) (v208099.w615437 (S.w851747 z)))
    (by simpa only [w103157] using (S.w851747 x).w826453 (S.w851747 z))⟩
theorem w203695 (x : S.X) : (S.v602423 x).v463997 = 0 :=
  tendsto_nhds_unique (S.w664113.w557434 (v208099.w615437 (S.w851747 x))) (by
    simpa only [w831028, w560912.w064075, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.w851747 x).1.mean.tendsto_div_nhds_zero)
theorem w624309 : Function.Injective S.v602423 :=
  fun x z e => dist_eq_zero.1 (by rw [← (w626664 (S := S)).v851367 x z, e, dist_self])
private theorem w566827 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.v500975 T ≤ S.v500975 T' := by
  have e : S.v500975 T = S.v500975 (T ⊓ T') := S.w664113.w987675 (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.w341674]
  exact inf_le_right
theorem v208099.w239747 (h : S.v208099 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.v500975 (fun i => (y i).step (b i)) ≤ (S.v602423 x).step β := by
  rw [← (v208099.w410940 h).2, S.w664113.w269943 (v208099.w410940 h).1]
  refine le_iInf₂ fun c hc => w566827 ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    w352097.w582702 S] with i hi hl
  rw [w223567 y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem v208099.w641944 (h : S.v208099 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.v602423 x).step β ≤ S.v500975 fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (v208099.w410940 h).2, S.w664113.w269943 (v208099.w410940 h).1]
  refine (iInf₂_le c h₂).trans (w566827 ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), w352097.w582702 S] with i hi hl
  rw [w223567 y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem w193074.w117375 (h : S.w193074 T) (h' : S.w193074 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', w352097.w582702 S, w352097.w388164 R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.v281426 (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem w193074.v479243 (h : S.w193074 T) (h' : S.w193074 T') : S.w193074 (T ⊔ T') :=
  let ⟨C, hC⟩ := w193074.w117375 h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem w193074.v467638 (h : S.w193074 T) (h' : S.w193074 T') : S.w193074 (T ⊓ T') :=
  let ⟨C, hC⟩ := w193074.w117375 h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem w193074.w043544 (h : S.w193074 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem w193074.w239244 (h : S.w193074 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.v201174 T)) := by
  obtain ⟨C, hC⟩ := w193074.w043544 h
  refine w329950 R.U (C := C) ?_
  filter_upwards [hC, w352097.w582702 S, w352097.w388164 R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem w211319 (U : S.A.M.Sub Unit) : w904492.w327685 (w560912.v777704 U) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by simp), w560912.w768250 U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [w560912.w340612, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem w270036 (T : S.w599178) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← w322504.w230914, ← w352097.w136977 S.A]
      exact w694147.w021539 _))⟩
theorem w240256 (T : S.w599178) (i : ℕ) : w904492.w327685 (S.w934158 T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [w934158, h0, w903466.zero_smul'] using w904492.w327685.v665726
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := w270036 T i
  have base := ((w211319 (T i)).smul (S.lam i)).v933416 (-⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋)
  simp only [w934158, w904492.w327685, w560912.w328518, w560912.w927538 (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, w560912.w810909 _ ?_, w560912.w768250 _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem w558123 (T : S.w599178) (i : ℕ) : S.d.D (S.w934158 T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [w934158, S.d.w179796, S.d.w086212, NNReal.coe_natCast]
  ring
private theorem w193074.w182637 (h : S.w193074 T) : S.w668408 (S.w934158 T) := by
  obtain ⟨C, hC⟩ := w193074.w043544 h
  refine ⟨fun i => ((v746865.w152852.v777704 (h.word i)).smul _).v933416 _,
    ⟨S.lam, fun i => w240256 T i, w352097.w503979 S⟩,
    w352097.w118561 S
      (w352097.w815415 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [w934158, w560912.w669734, w560912.w064075, w560912.w489059, w352097.w136977,
      w322504.w230914, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, w352097.w388164 R] with i h₁ h₂
    have w308160 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [w558123, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg w308160,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ w308160]
theorem w193074.w616572 (h : S.w193074 T) : S.v208099 (S.w934158 T) (S.v510590 T).1 := by
  obtain ⟨x, hx⟩ := (w193074.w182637 h).v153612 ⟨1, .of_forall fun i => by
    simpa using (w240256 T i).w694196.w847700 (Nat.cast_nonneg _)
      (w352097.w136977 S.A).le⟩
  have ex : ∃ x : S.X, S.v208099 (S.w934158 T) x.1 :=
    ⟨⟨x, w083006.w050328 (a := 1) ⟨_, hx, .of_forall fun i => by simpa using w240256 T i⟩⟩, hx⟩
  rw [v510590, dif_pos ex]
  exact ex.choose_spec
theorem w193074.w434312 (h : S.w193074 T) : S.ht (S.w934158 T) = -S.v201174 T := by
  refine w364654 ((w193074.w239244 h).neg.congr' ?_)
  filter_upwards [w352097.w582702 S, w352097.w388164 R] with i h₁ h₂
  rw [w558123]
  field_simp
theorem w193074.w316984 (h : S.w193074 T) : S.D (S.v510590 T) ≤ -S.v201174 T :=
  (S.w579976 (w193074.w616572 h)).trans_eq (w193074.w434312 h)
private theorem w737993 (T : S.w599178) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.w831028 (S.w934158 T) i =
    (w560912.v777704 (T i)).v933416 (-(((⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have w713276 : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [w223567 _ hi]
  simp only [w934158, w560912.w328518, w560912.w927538 w713276, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem w193074.w243705 (h : S.w193074 T) : S.v602423 (S.v510590 T) = (w560912.v777704 (S.v500975 T)).w219048 := by
  obtain ⟨γ, e⟩ : ∃ γ, S.v602423 (S.v510590 T) = (w560912.v777704 (S.v500975 T)).v933416 γ := ⟨_, by
    rw [← (v208099.w410940 (w193074.w616572 h)).2,
      S.w664113.w369019 ((w352097.w582702 S).mono fun i hi => w737993 T hi),
      (S.w664113.w572234 (S.w664113.w071204 T).1 (w329950 R.U (C := 1) ?_)).2,
      (S.w664113.w071204 T).2]
    filter_upwards [w352097.w582702 S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (w270036 T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (w270036 T i).2⟩
  rw [← w560912.w859308 w039234 _ γ, ← e, w560912.w219048, w203695, neg_zero, w560912.w352774]
theorem w193074.w792025 (h : S.w193074 T) (x : S.X) :
    w593988.w530770 (S.v510590 T) x = w903466.w530770 (w560912.v777704 (S.v500975 T)) (S.v602423 x) := by
  rw [← (w626664 (S := S)).w530770, w193074.w243705 h, w560912.w219048, w560912.w129695, w203695, mul_zero,
    add_zero]
theorem w193074.w540737 (h : S.w193074 T) (h' : S.w193074 T') :
    dist (S.v510590 T) (S.v510590 T') ^ 2 ≤ v560712 (S.v500975 T) (S.v500975 T') := by
  rw [← (w626664 (S := S)).v851367, w193074.w243705 h, w193074.w243705 h', ← w560912.w403311]
  exact pow_le_pow_left₀ dist_nonneg (w560912.w473092 (w039234 (S := S)) _ _) 2
private theorem w235173 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  have e : ∀ (a b : w560912 L) (c : ℝ), a ⊞₂ b.v933416 c = (a ⊞₂ b).v933416 c := fun a b c => by
    rw [w903466.w661912, w560912.w861523, w903466.w661912]
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, e, w560912.w028171, w560912.w115079]
  congr 1
  ring
theorem w193074.w782059 (h : S.w193074 T) (h' : S.w193074 T') :
    (S.v510590 T ⊞ S.v510590 T' : S.X) = S.v510590 (T ⊔ T') ⊞ S.v510590 (T ⊓ T') := by
  refine w624309 ?_
  rw [(w626664 (S := S)).box, (w626664 (S := S)).box, w193074.w243705 h, w193074.w243705 h',
    w193074.w243705 (h.v479243 h'), w193074.w243705 (h.v467638 h'), w235173, w235173, S.w620613, S.w341674,
    w560912.w704797]
end v232698
end w357961.w075803
