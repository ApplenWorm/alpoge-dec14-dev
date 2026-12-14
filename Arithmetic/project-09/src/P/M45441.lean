module

public import P.M73340
public import P.M44989
public import P.M58991
import P.M86432
import P.M36161
import P.M39212

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
open v746865
variable {A : v746865} (d : v622112 A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w788067 (h : A.w152852 y) : Integrable fun a => d.deg (y.step a) :=
  w560912.w517048 h.1 d.deg d.w978364 d.w379882
theorem w285291 (h : A.w152852 y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem w379477 : d.D 0 = 0 := by
  simp only [D, w560912.w767154, apply_ite d.deg, d.w379882, d.w978364, ite_self, integral_zero, neg_zero]
theorem w086212 {S : A.M.Sub Unit} : d.D (w560912.v777704 S) = -d.deg S := by
  have e : (fun a => d.deg ((w560912.v777704 S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [w560912.w810909 S h₀, d.w379882, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [w560912.w429276 S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [w560912.w768250 S h₁, d.w978364, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem w316874 (g : w354531 v642603) (h : A.w152852 y) : d.D (A.tow058570.v481252 g y) = d.D y := by
  simp only [D, w058570.w372066, d.act g _ (h.2 _)]
theorem w179796 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).v933416 c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).v933416 c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.zero_smul', d.w379477, NNReal.coe_zero, zero_mul]
  · simp only [D, w560912.w927538 hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem w277124 (h : A.w152852 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.v189190 δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using w560912.w769969 h.1 hδ (fun S => -d.deg S) (by rw [d.w978364, neg_zero])
    (by rw [d.w379882, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem w969329 (h : A.w152852 y) (a : ℝ≥0) : d.D (y.v311397 a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.w788067 h) (d.w788067 (h.v311397 a)) fun b => ?_)
  simp only [w560912.w664324]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.w379882.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.w978364.symm
theorem w878571 : ∀ᶠ C in atTop, d.w461594 C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √w157601) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.w152852 (((A.F x).v189190 δ θ hδ).v311397 a) := by
    refine ⟨w560912.w884666 _ θ hδ a, fun b => ?_⟩
    rw [w560912.w664324]
    split_ifs
    exacts [w515103, w819018 ⟨x, _, hx, rfl⟩, w870049]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.v466085 hδ
  have bound : ∀ b, -d.deg ((((A.F x).v189190 δ θ hδ).v311397 a).step b) ≤
      (3 + 4 * √w157601) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [w560912.w664324]
    split_ifs
    · rw [d.w379882, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.tow058570.w818045 hx]
      refine w696420 x.v466085 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.w978364, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.w788067 fin).neg ((w042757 hs).const_mul _) bound
  rw [integral_const_mul, w080894 hs] at le
  rw [D, ← integral_neg, (A.tow058570.w292090 hx).2]
  exact le.trans (by nlinarith)
theorem w631431 : ∀ᶠ C in atTop, d.w292158 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR w971534 w001209 hy hz
  have h := d.w602736 hδ hR w971534 w001209 hy hz d.deg d.w978364 d.w379882 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.v281426 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [w354763, D]
  linarith

include d in
theorem w456809 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).w907786 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.v345744 ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.w602736 hδ (le_max_right R δ) w971534 w001209 (hy.w336688 (le_max_left R δ))
    (hz.w336688 (le_max_left R δ)) (fun S => A.w689796 ℓ S n) (w740316 ℓ n) (w349116 ℓ hn)
    (fun w336998 => if w336998 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun w336998 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [w378804 ℓ w971534.1 hn, w378804 ℓ w001209.1 hn, w378804 ℓ (w971534.box w001209).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [w746029 ℓ d hS hS' n]
include d in
theorem w462413 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R) (P : Nat.Primes) :
    dist (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ^ 2 ≤ 8 * R * A.v345744 P y z ∧
      w530770 (A.w420401 P y) (A.w420401 P z) ≤ w530770 y z + 4 * R * A.v345744 P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg w322504.w553964 (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [w322504.w629957, ← w322504.v296260, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := w560912.w542077 (w103714 P (hy.box hδ hz)).w694196
    ((w103714 P hy).box hδ (w103714 P hz)).w694196
  have h₃ := mul_le_mul_of_nonneg_left (d.w781438 hδ w971534 w001209 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [w466093, w909958, w909958, w466093, w466093] at h₂
  constructor <;> linarith

variable (ν : v001272 A) {S : A.M.Sub ι}
include d in
theorem w029602 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.v968609 S) (n : A.X ℓ) :
    0 ≤ A.w729919 ℓ t S n := by
  have pure := (A.w087250 ℓ (v569334 t S)).1
  rw [w178566] at pure
  have h := v556251.w626198 t (A.w087250 ℓ S).1 pure (A.w087250 ℓ (v746865.w373349 t S)).1 (A.w536965 ℓ t S)
    (w892656 ℓ (d.summable t S hS)) n.pt.2
  simp only [w729919, w884184, w689796, w178566]
  linarith
theorem _root_.w357961.v746865.w789917 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.w729919 ℓ t S n = 0 := by
  rw [w729919, w868590, w299091 ℓ h, w073789 h, w740316, w012712 ℓ h]
  simp
theorem w481860 (t : Matrix κ ι ℤ) (hS : A.v968609 S) :
    d.w907786 S t = d.w733565 ν S - d.w733565 ν (v569334 t S) - d.w733565 ν (v746865.w373349 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.w729919 ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.w884184 ℓ.1 t S) := by
  rw [w907786, v746865.v918804, ← (w337974 (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [w733565, w729919, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem w001528 (t : Matrix κ ι ℤ) (hS : A.v968609 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.w733565 ν S - d.w733565 ν (v569334 t S) - d.w733565 ν (v746865.w373349 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ t S ≤
      d.w907786 S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.w884184 ℓ t S ≤ A.v918804 t S := by
    rw [← Finset.sum_union hs]
    exact (w337974 (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have w731930 : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.w729919 ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.w029602 ℓ t hS _)
  simp only [w729919, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at w731930
  simp only [w907786, w733565]
  linarith
theorem w772610 (S : A.M.Sub ι) : d.w733565 (v001272.triv A) S = d.deg S := by simp [w733565, v001272.triv]
theorem w115126 (y : A.M.F) : d.w664959 (v001272.triv A) y = d.D y := by simp [w664959, v001272.triv]
theorem w000748 : d.w733565 ν (⊥ : A.M.Sub ι) = 0 := by simp [w733565, d.w978364, w740316]
theorem w780555 : d.w733565 ν (⊤ : A.M.Sub ι) = 0 := by simp [w733565, d.w379882, w349116 _ (ν.w907786 _)]
theorem w852024 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.v968609 S) :
    d.w907786 S t = d.w733565 ν S - d.w733565 ν (v746865.w373349 t S) := by
  rw [d.w481860 ν t hS, w073789 h, d.w000748]
  simp [w789917 _ h, w868590, w299091 _ h]
theorem w582360 {S' : A.M.Sub κ} (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.w733565 ν (w550236 S S') = d.w733565 ν S + d.w733565 ν S' := by
  simp only [w733565, d.w530411 S S' hS hS', w978424, mul_add, Finset.sum_add_distrib]
  ring
theorem w931814 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) :
    d.w733565 ν (w904492.w264436 U) = ∑ j, d.w733565 ν (U j) := by
  simp only [w733565, d.w296861 h, w419325, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem w498278 (h : A.w152852 y) : d.w664959 ν y = -∫ a, d.w733565 ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.w689796 ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (w560912.w517048 h.1 (fun S => A.w689796 ℓ S (ν.n ℓ)) (w740316 ℓ _) (w349116 ℓ (ν.w907786 ℓ))).const_mul _
  simp only [w664959, D, w733565, w378804 _ h.1 (ν.w907786 _)]
  rw [integral_add (d.w788067 h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem w431786 (h : A.w152852 y) {R : ℕ} (hy : w904492.w327685 y R) :
    d.w664959 ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.w733565 ν (y.step i) := by
  rw [d.w498278 ν h, (w438137.2 hy).w266065 one_pos (d.w733565 ν) (d.w000748 ν)
    (d.w780555 ν) (mul_one _).ge]
  simp
theorem _root_.w357961.v746865.w308600 (ℓ : Nat.Primes) {R : ℕ} (hy : w904492.w327685 y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).w907786 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.w689796 ℓ (y.step i) n := by
  have hy' := w438137.2 hy
  rw [w378804 ℓ (hy'.v328050 one_pos) hn,
    hy'.w266065 one_pos (fun S => A.w689796 ℓ S n) (w740316 ℓ n) (w349116 ℓ hn) (mul_one _).ge]
  simp
theorem w659418 {C : ℝ} (hC : d.w292158 C) (hδ : 0 < δ) (hR : δ ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z)
    (hy : w510657 y δ R) (hz : w510657 z δ R) :
    d.w664959 ν (y ⊞₂ z) ≤ d.w664959 ν y + d.w664959 ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR w971534 w001209 hy hz
  have part := (d.w729384 hδ w971534 w001209 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (w643934 ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.w456809 hδ w971534 w001209 hy hz ℓ (ν.n ℓ) (ν.w907786 ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [w354763] at box
  simp only [w664959]
  linarith
theorem _root_.w357961.v746865.w119051 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.w464261 u y z = ∑ ℓ ∈ s, A.w087282 ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.w087282 ℓ u y z = 0
  rw [w087282, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).w453492 z z).2.2.2.1, w877358.w206923, mul_zero]
theorem _root_.w357961.v746865.w884901 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.w464261 u y z| ≤ Real.log |(u : ℝ)| * (w225675 z.w219048 * w225675 y.w219048) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.w087282 ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (w225675 z.w219048 * w225675 y.w219048) := fun ℓ => by
    obtain ⟨-, -, w617739, base, -⟩ := (A.pl ℓ).w453492 z z
    have h := (A.pl ℓ).w459121 y ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, w617739 (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [w087282, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [w119051 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (w603083 _) (w603083 _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (w000981 u)

end v622112
end w357961
