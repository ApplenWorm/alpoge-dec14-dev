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
  filter_upwards [w582702 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem w460392 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.w084376, w388164 R] with i hi w513829
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le w513829 (by norm_num)).trans (le_abs_self _))

theorem w195281 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.w084376, w388164 R] with i hi w513829
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le w513829 (by norm_num)
  have w778835 := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (w913560.w508728 (R := R))
  exact ((w460392 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (w778835.congr_left fun i => by simp only [Function.comp]; ring)

theorem w886006 {s₁ s₂ : v998482} (h₁ : R.v860484 s₁) (h₂ : R.v860484 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, w388164 R] with i h₁ h₂ w513829
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → v746865.w494126 S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : v998482}

namespace w199009

theorem w169412 (h : w199009 S E N H c) :
    (fun i => ((E i).w492462 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem w182507 (h : w199009 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).w492462 ^ 2 * Real.log (2 * (E i).H * (E i).w492462)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).w492462)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.w169412.trans (w460392 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).w492462) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).w492462)
    rw [h.w634693, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.w169412.pow 2).const_mul_left C).mul log)

theorem v187697 (h : w199009 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).w932892 (v385319 (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (w994430 _ (h.w858857 i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem w841282 (h : w199009 S E N H c) (h₁ : R.v860484 s₁) (h₂ : R.v860484 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.v208099 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).v892529 (v385319 (s₁ i, s₂ i)) ∧ w904492.w327685 (y i) (E i).w492462 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).w932892 (v385319 (s₁ i, s₂ i)) := hs.mono fun i hi => h.v187697 hi.1 hi.2.2
  have fin := fun i => v746865.w893040 (E i).tov999155 (E i).fin (v385319 (s₁ i, s₂ i))
  have mean : (fun i => ((E i).v892529 (v385319 (s₁ i, s₂ i))).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).w775319 hi, (E i).w818702 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).v892529 (v385319 (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.w182507 S.c₀).add ((h.w169412.pow 2).mul (w886006 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.w285291 (fin i))]
    exact ((S.hA.w688688 (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, w501155, w118672⟩ := v232698.w792601 _ (fun i => (E i).w492462)
    (off.mono fun i hi => ⟨fin i, (E i).w775319 hi ▸ (E i).w093978 hi.1⟩)
    (h.w169412.trans (w503979 S)) mean height
  obtain ⟨x, rep⟩ := adm.v153612
    ⟨c, h.range.mono fun i hi => ((w501155 i).w694196.w847700 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.w083006 c :=
    ⟨y, rep, h.range.mono fun i hi => (w501155 i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, v232698.w083006.w050328 bdd⟩, y, rep, w118672.mono fun i hi => ⟨hi, w501155 i⟩⟩
end w199009

abbrev v739766 (s₁ s₂ : v998482) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev w822533 (N : Fin k → ℤ) (u : Fin k → S.v286093) (s₁ s₂ : v998482) : S.v286093 := fun p =>
  v568159 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => w910115 (N v : ZMod p.2)) (fun v => u v p) (w910115 (v739766 s₁ s₂ p))

theorem v141600 {u : v998482} (hu : R.v860484 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.w113581, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.w042499 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem w877747 (R : w913560) (hN : Function.Injective N) :
    ∀ᶠ p in R.w113581, Function.Injective fun v => (N v : ZMod p.2) := by
  have w560302 : ∀ v w, ∀ᶠ p in R.w113581, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (v141600 (w913560.w058786 _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (w560302 v)] with p hp v w e
  by_contra w713276
  exact hp v w w713276 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem w199009.v040221 (h : w199009 S E N H c) (hN : Function.Injective N) (h₁ : R.v860484 s₁) (h₂ : R.v860484 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.v208099 y x.1)
    (w118672 : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).v892529 (v385319 (s₁ i, s₂ i))) :
    S.v035323 x (w822533 N (fun v p => S.A.w420401 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose w336717 nonneg sum w938749 using fun i => S.hA.goodReduction (E i)
  have total := ((h.w169412.const_mul_left 2).mul (h.w182507 S.c₀)).trans_isLittleO (w195281 S)
  have small := R.w077154 w336717 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.w113581, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (v141600 (h₁.add ((w913560.w058786 (N v)).mul h₂).v480196)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).w492462 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.w169412.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (w838450 S) |>.congr_left fun i => pow_one _)
  refine (v232698.w667377 rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.w150986)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, w877747 R hN, v141600 h₂ (hs.mono fun _ hi => hi.1),
    R.w150986.eventually w118672, R.w150986.eventually (w388164 R)] with p small off inj unit w118672 w513829
  have w305471 := w320967 (E p.1) (h.w858857 p.1) p.2 (fun E' red => (w938749 p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : w336717 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ w513829))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), w118672]
  exact w305471.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end w357961.w075803.w353126
