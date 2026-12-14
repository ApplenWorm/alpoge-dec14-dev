module

public import P.M56830
public import P.M55885
import P.M11041
import P.M34102

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w353126
open w352097
variable {R : w913560} (S : v232698 R) {k : ℕ}

structure w199009 (E : ℕ → v746865.w494126 S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  w858857 : ∀ i v, (E i).w858857 v = v272779 (N v)
  adm : ∀ v, S.w668408 fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).w492462 : ℝ) ≤ c * S.lam i
  w634693 : ∀ i, (E i).H = H

theorem v227764 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [w582702 S] with i one
  have := Nat.ceil_lt_add_one (mul_nonneg a.2 (Nat.cast_nonneg (S.lam i)))
  calc ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ a * S.lam i + 1 := this.le
    _ ≤ a * S.lam i + S.lam i := by linarith
    _ = _ := by ring

theorem w460392 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound 1 ?_
  filter_upwards [R.hU S.w084376, w388164 R] with i le one
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
  exact le.trans (Real.rpow_le_self_of_one_le one (by norm_num))

theorem w195281 :
    (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have w812040 : (fun i => R.J i ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 :=
    (isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 4)).comp_tendsto R.w508728
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) w812040
  filter_upwards [R.hU S.w084376, w388164 R] with i le one
  have w778835 : (S.lam i : ℝ) ^ 3 ≤ R.J i := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem w886006 {s₁ s₂ : v998482} (h₁ : R.v860484 s₁) (h₂ : R.v860484 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, b₁⟩ := h₁
  obtain ⟨C₂, b₂⟩ := h₂
  refine .of_bound (|C₁| + |C₂|) ?_
  filter_upwards [b₁, b₂, w388164 R] with i e₁ e₂ one
  have w609506 : ∀ C, |C| ≤ |C₁| + |C₂| → Real.exp (C * R.J i) ≤ Real.exp ((|C₁| + |C₂|) * R.J i) :=
    fun C hC => Real.exp_le_exp.2 (by nlinarith [le_abs_self C])
  simp only [ht]
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by linarith)]
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with m0 | m0
  · rw [m0, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 m0), Nat.cast_max]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact max_le (e₁.trans (w609506 _ (by simp))) (e₂.trans (w609506 _ (by simp)))

variable {S} {E : ℕ → v746865.w494126 S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : v998482}

namespace w199009

theorem w169412 (h : w199009 S E N H c) :
    (fun i => ((E i).w492462 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine .of_bound c ?_
  filter_upwards [h.range] with i le
  simpa only [Real.norm_natCast] using le

theorem w182507 (h : w199009 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).w492462 ^ 2 * Real.log (2 * (E i).H * (E i).w492462)) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).w492462)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound 1 (.of_forall fun i => ?_))
      ((h.w169412.trans (w460392 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * (H : ℝ) * (E i).w492462) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).w492462)
    rw [one_mul, h.w634693, Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)]
    exact Real.log_le_self (by positivity)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add
    (((h.w169412.pow 2).const_mul_left C).mul log)

theorem v187697 (h : w199009 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).w932892 (v385319 (s₁ i, s₂ i)) := by
  refine ⟨fun e => h₂ ?_, fun v => ?_⟩
  · simpa [v385319] using congrArg Prod.snd e
  · have hg : (E i).g v = w837720 ℚ (v272779 (N v)) := by rw [(E i).cast v, h.w858857 i v]
    show (E i).v957874 v ((s₁ i : ℚ), (s₂ i : ℚ)) ≠ 0
    rw [w994430 (E i).tov999155 hg]
    exact_mod_cast sub_ne_zero.2 (h₁ v)

theorem w841282 (h : w199009 S E N H c) (h₁ : R.v860484 s₁) (h₂ : R.v860484 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.v208099 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).v892529 (v385319 (s₁ i, s₂ i)) ∧ w904492.w327685 (y i) (E i).w492462 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).w932892 (v385319 (s₁ i, s₂ i)) := by
    filter_upwards [hs] with i hi
    exact h.v187697 hi.1 hi.2.2
  have fin : ∀ i, S.A.w152852 ((E i).v892529 (v385319 (s₁ i, s₂ i))) := fun i =>
    v746865.w893040 (E i).tov999155 (E i).fin _
  have mean : (fun i => ((E i).v892529 (v385319 (s₁ i, s₂ i))).v463997) =o[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) := by
    refine (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr' ?_
      .rfl
    filter_upwards [off] with i hi
    rw [← (E i).w775319 hi, (E i).w818702 hi.1]
  have height : (fun i => S.d.D ((E i).v892529 (v385319 (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound 1 ?_)
      ((h.w182507 S.c₀).add ((h.w169412.pow 2).mul (w886006 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    have le := S.hA.w688688 (E i) (s₁ i, s₂ i) hi.2.1 hoff
    rw [one_mul, Real.norm_of_nonneg (S.d.w285291 (fin i))]
    refine le_trans ?_ (Real.le_norm_self _)
    linarith
  obtain ⟨y, adm, w501155, w118672⟩ := v232698.w792601 _ (fun i => (E i).w492462)
    (off.mono fun i hi => ⟨fin i, (E i).w775319 hi ▸ (E i).tov999155.w093978 hi.1⟩)
    (h.w169412.trans (w503979 S)) mean height
  obtain ⟨x, rep⟩ := adm.v153612 ⟨c, by
    filter_upwards [h.range] with i hi
    exact ((w501155 i).w694196.w847700 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.w083006 c := ⟨y, rep, by
    filter_upwards [h.range] with i hi
    exact (w501155 i).v558824 (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  refine ⟨⟨x, v232698.w083006.w050328 bdd⟩, y, rep, ?_⟩
  filter_upwards [w118672] with i hi
  exact ⟨hi, w501155 i⟩

end w199009

abbrev v739766 (s₁ s₂ : v998482) (p : ℕ × Nat.Primes) : ZMod p.2 :=
  (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev w822533 (N : Fin k → ℤ) (u : Fin k → S.v286093) (s₁ s₂ : v998482) : S.v286093 := fun p =>
  v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => w910115 (N v : ZMod p.2)) (fun v => u v p)
    (w910115 (v739766 s₁ s₂ p))

theorem v141600 {u : v998482} (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w113581, (u p.1 : ZMod p.2) ≠ 0 := by
  filter_upwards [R.w042499 u hu h0] with p hp e
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem w877747 (R : w913560) (hN : Function.Injective N) :
    ∀ᶠ p in R.w113581, Function.Injective fun v => (N v : ZMod p.2) := by
  have all : ∀ v w, ∀ᶠ p in R.w113581, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    rcases eq_or_ne v w with rfl | w285451
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [v141600 (w913560.w058786 _)
        (.of_forall fun _ => sub_ne_zero.2 (hN.ne w285451))] with p hp _ using hp
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (all v)] with p hp v w e
  by_contra w285451
  exact hp v w w285451 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem w199009.v040221 (h : w199009 S E N H c) (hN : Function.Injective N) (h₁ : R.v860484 s₁)
    (h₂ : R.v860484 s₂) (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y}
    (rep : S.v208099 y x.1) (w118672 : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).v892529 (v385319 (s₁ i, s₂ i))) :
    S.v035323 x (w822533 N (fun v p => S.A.w420401 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose w336717 w810437 w231145 w070710 using fun i => S.hA.goodReduction (E i)
  have total := ((h.w169412.const_mul_left 2).mul (h.w182507 S.c₀)).trans_isLittleO
    (w195281 S)
  have small := R.w077154 w336717 (.of_forall w810437) (by
    filter_upwards [total.bound one_pos] with i hi t
    refine (w231145 i t).trans ((Real.le_norm_self _).trans (hi.trans ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity)])
  have unit : ∀ v, ∀ᶠ p in R.w113581, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    v141600 (by convert h₁.add ((w913560.w058786 (N v)).mul h₂).v480196 using 1; ext; simp
      [sub_eq_add_neg]) (hs.mono fun i hi => sub_ne_zero.2 (hi.2 v))
  have four : (fun i => 4 * ((E i).w492462 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := by
    refine (h.w169412.const_mul_left 4).trans_isLittleO ?_
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (w838450 S)
  refine (v232698.w667377 rep).congr (IsLittleO.of_pow (n := 2) ?_ two_ne_zero)
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (four.comp_tendsto R.w150986)
  filter_upwards [small, eventually_all.2 unit, w877747 R hN,
    v141600 h₂ (hs.mono fun _ hi => hi.1), R.w150986.eventually w118672,
    R.w150986.eventually (w388164 R)] with p w740289 hunit hinj hs₂ w789555 one
  have w305471 := w320967 (E p.1) (h.w858857 p.1) p.2
    (fun E' w745764 => (w070710 p.1 p.2 E' w745764).2 (s₁ p.1, s₂ p.1)) hinj hs₂ hunit
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), one_mul, w789555]
  exact w305471.trans ((mul_le_of_le_one_right (by positivity) (w740289.trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ one)))).trans (Real.le_norm_self _))

end w357961.w075803.w353126
