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
private theorem w964042 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem w340905 (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' w336998, (if w336998 = ℓ then (-1 : ℝ) else 0) * X w336998 = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem w046131 (hy : w510657 y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg w919496.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : w919496.val (⊤ : A.M.Sub Unit) = 1 := w322504.w948958.trans A.mass
  rw [w694147.val_bot, hm] at h
  exact one_ne_zero h

theorem w788067 (h : A.w152852 y) : Integrable fun a => d.deg (y.step a) :=
  w560912.w517048 h.1 (fun S => d.deg S) d.w978364 d.w379882
theorem w285291 (h : A.w152852 y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem w379477 : d.D 0 = 0 := by
  simp [D, w560912.w767154, apply_ite d.deg, w379882, w978364]
theorem w086212 {S : A.M.Sub Unit} : d.D (w560912.v777704 S) = -d.deg S := by
  have : (fun a => d.deg ((w560912.v777704 S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [w560912.w340612, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, w379882]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, w978364]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem w316874 (g : w354531 v642603) (h : A.w152852 y) : d.D (A.tow058570.v481252 g y) = d.D y := by
  simp only [D, w058570.w372066, d.act g _ (h.2 _)]
theorem w179796 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).v933416 c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).v933416 c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.zero_smul', w379477, NNReal.coe_zero, zero_mul]
  · simp only [D, w560912.w927538 hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem w277124 (h : A.w152852 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.v189190 δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := w560912.w769969 h.1 hδ (fun S => -d.deg S) (by simp [w978364]) (by simp [w379882])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem w969329 (h : A.w152852 y) (a : ℝ≥0) : d.D (y.v311397 a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.w788067 h) (d.w788067 (h.v311397 a)) fun b => ?_
  simp only [w560912.w664324]
  split_ifs <;> simp [w379882, w978364, d.nonpos _ (h.2 b)]
theorem w878571 : ∀ᶠ C in atTop, d.w461594 C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √w157601) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.tow058570.w292090 hx).2 ▸ w603083 _
  have w424931 : ∀ b, (((A.F x).v189190 δ θ hδ).v311397 a).step b = ⊤ ∨ (((A.F x).v189190 δ θ hδ).v311397 a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).v189190 δ θ hδ).v311397 a).step b = (A.F x).step b' := by
    intro b
    simp only [w560912.w664324, w560912.w722726]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.w152852 (((A.F x).v189190 δ θ hδ).v311397 a) := ⟨w560912.w884666 _ θ hδ a, fun b => by
    rcases w424931 b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [v746865.w515103, v746865.w870049, v746865.w819018 ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).v189190 δ θ hδ).v311397 a) ≤
      ∫ b, (3 + 4 * √w157601) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.w788067 fin).neg ((w042757 hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √w157601) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases w424931 b with e | e | ⟨b', hb, e⟩
    · rw [e, w379882, neg_zero]
      exact hpos
    · rw [e, w978364, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.tow058570.w818045 hx] at h1
      have h2 := w696420 hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, w080894 hs] at hle
  rw [(A.tow058570.w292090 hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem w631431 : ∀ᶠ C in atTop, d.w292158 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR w971534 w001209 hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.w602736 hδ hR w971534 w001209 hy hz (fun S => d.deg S) d.w978364 d.w379882 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (w964042 ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.v281426 hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [w354763, D]
  linarith

include d in
theorem w456809 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).w907786 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.v345744 ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.w602736 hδ (le_max_right R δ) w971534 w001209 (hy.w336688 (le_max_left R δ))
    (hz.w336688 (le_max_left R δ)) (fun S => A.w689796 ℓ S n) (v746865.w740316 ℓ n) (v746865.w349116 ℓ hn)
    (fun w336998 => if w336998 = ℓ then -1 else 0) (1 / Real.log 2) (fun w336998 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [w340905, mul_zero, sub_zero] at key
    rw [v746865.w378804 ℓ w971534.1 hn, v746865.w378804 ℓ w001209.1 hn,
      v746865.w378804 ℓ (w971534.box w001209).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log w336998 := Real.log_le_log two_pos (by exact_mod_cast w336998.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [w340905]
    linarith [v746865.w746029 ℓ d hS hS' n]
include d in
theorem w462413 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R) (P : Nat.Primes) :
    dist (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) ^ 2 ≤ 8 * R * A.v345744 P y z ∧
      w530770 (A.w420401 P y) (A.w420401 P z) ≤ w530770 y z + 4 * R * A.v345744 P y z := by
  have hR := w046131 hy
  have hl := mul_le_mul_of_nonneg_left (d.w781438 hδ w971534 w001209 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := w560912.w542077 (v746865.w103714 P (w510657.box hδ hy hz)).w694196
    (w510657.box hδ (v746865.w103714 P hy) (v746865.w103714 P hz)).w694196
  have e1 := w909958 y z
  have e2 := w909958 (A.w420401 P y) (A.w420401 P z)
  rw [v746865.w466093, v746865.w466093] at e2
  rw [v746865.w466093] at h2
  constructor <;> linarith

variable (ν : v001272 A) {S : A.M.Sub ι}
include d in
theorem w029602 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.v968609 S) (n : A.X ℓ) :
    0 ≤ A.w729919 ℓ t S n := by
  have hK : (A.pl ℓ).T.v229830 (A.w199037 ℓ S ⊓ v747052.Sub.v663963 t ⊥) := by
    rw [← v746865.w178566]
    exact (A.w087250 ℓ _).1
  have := (A.pl ℓ).T.w626198 (n := n.pt.1) t (A.w087250 ℓ S).1 hK (A.w087250 ℓ (v746865.w373349 t S)).1
    (A.w536965 ℓ t S) (v746865.w892656 ℓ (d.summable t S hS)) n.pt.2
  rw [← v746865.w178566] at this
  simp only [v746865.w729919, v746865.w689796, v746865.w884184]
  linarith
theorem _root_.w357961.v746865.w789917 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.w729919 ℓ t S n = 0 := by
  simp [v746865.w729919, v746865.w868590, v746865.w299091 ℓ h, v746865.w073789 h, v746865.w740316,
    v746865.w012712 ℓ h]
theorem w481860 (t : Matrix κ ι ℤ) (hS : A.v968609 S) :
    d.w907786 S t = d.w733565 ν S - d.w733565 ν (v569334 t S) - d.w733565 ν (v746865.w373349 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.w729919 ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.w884184 ℓ.1 t S) := by
  have h2 := (v746865.w337974 (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [w907786, w733565, v746865.v918804, v746865.w729919, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem w001528 (t : Matrix κ ι ℤ) (hS : A.v968609 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.w733565 ν S - d.w733565 ν (v569334 t S) - d.w733565 ν (v746865.w373349 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ t S ≤
      d.w907786 S t := by
  have hsum := v746865.w337974 (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (w964042 ℓ) (by rw [v746865.w868590]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.w029602 ℓ t hS (ν.n ℓ)) (w964042 ℓ)
  simp only [v746865.w729919, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [w733565, w907786, v746865.v918804] at h1 ⊢
  linarith
theorem w772610 (S : A.M.Sub ι) : d.w733565 (v001272.triv A) S = d.deg S := by
  simp [w733565, v001272.triv]
theorem w115126 (y : A.M.F) : d.w664959 (v001272.triv A) y = d.D y := by
  simp [w664959, v001272.triv]
theorem w000748 : d.w733565 ν (⊥ : A.M.Sub ι) = 0 := by
  simp [w733565, w978364, v746865.w740316]
theorem w780555 : d.w733565 ν (⊤ : A.M.Sub ι) = 0 := by
  simp [w733565, w379882, v746865.w349116 _ (ν.w907786 _)]
theorem w852024 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.v968609 S) :
    d.w907786 S t = d.w733565 ν S - d.w733565 ν (v746865.w373349 t S) := by
  simp [w907786, w733565, v746865.w073789 h, w978364, v746865.w012712 _ h, v746865.v918804, v746865.w868590,
    v746865.w299091 _ h]
theorem w582360 {S' : A.M.Sub κ} (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.w733565 ν (w550236 S S') = d.w733565 ν S + d.w733565 ν S' := by
  simp only [w733565, d.w530411 S S' hS hS', v746865.w978424, mul_add, Finset.sum_add_distrib]
  ring
theorem w931814 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) :
    d.w733565 ν (w904492.w264436 U) = ∑ j, d.w733565 ν (U j) := by
  simp only [w733565, d.w296861 h, v746865.w419325, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem w498278 (h : A.w152852 y) : d.w664959 ν y = -∫ a, d.w733565 ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.w689796 ℓ (y.step a) (ν.n ℓ) :=
    w560912.w517048 h.1 (A.w689796 ℓ · (ν.n ℓ)) (v746865.w740316 ℓ _) (v746865.w349116 ℓ (ν.w907786 ℓ))
  simp only [w664959, D, w733565, v746865.w378804 _ h.1 (ν.w907786 _)]
  rw [integral_add (d.w788067 h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem w431786 (h : A.w152852 y) {R : ℕ} (hy : w904492.w327685 y R) :
    d.w664959 ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.w733565 ν (y.step i) := by
  rw [d.w498278 ν h, (w438137.2 hy).w266065 one_pos _ (d.w000748 ν) (d.w780555 ν)
    (r := R) (by simp)]
  simp
theorem _root_.w357961.v746865.w308600 (ℓ : Nat.Primes) {R : ℕ} (hy : w904492.w327685 y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).w907786 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.w689796 ℓ (y.step i) n := by
  have hm := w438137.2 hy
  rw [v746865.w378804 ℓ (hm.v328050 one_pos) hn,
    hm.w266065 one_pos (fun S => A.w689796 ℓ S n) (v746865.w740316 ℓ n) (v746865.w349116 ℓ hn) (r := R) (by simp)]
  simp
theorem w659418 {C : ℝ} (hC : d.w292158 C) (hδ : 0 < δ) (hR : δ ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z)
    (hy : w510657 y δ R) (hz : w510657 z δ R) :
    d.w664959 ν (y ⊞₂ z) ≤ d.w664959 ν y + d.w664959 ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR w971534 w001209 hy hz
  have hc := (d.w729384 hδ w971534 w001209 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (w964042 ℓ) (v746865.w643934 ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.w456809 hδ w971534 w001209 hy hz ℓ _ (ν.w907786 ℓ)) (w964042 ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [w664959, w354763] at hb ⊢
  linarith
theorem _root_.w357961.v746865.w119051 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.w464261 u y z = ∑ ℓ ∈ s, A.w087282 ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [v746865.w087282, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).w453492 z z).2.2.2.1, w877358.w206923, mul_zero]
theorem _root_.w357961.v746865.w884901 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.w464261 u y z| ≤ Real.log |(u : ℝ)| * (w225675 z.w219048 * w225675 y.w219048) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (w000981 u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.w087282 ℓ u y z| ≤ f ℓ * (w225675 z.w219048 * w225675 y.w219048) := fun ℓ => by
    have w815496 := ((A.pl ℓ).w453492 z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).w453492 z z).2.2.2.1] at w815496
    have hb := (A.pl ℓ).w459121 y ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [w815496, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [v746865.w087282, abs_mul, abs_of_nonneg (w964042 ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (w964042 ℓ)).trans_eq (by ring)
  rw [v746865.w119051 hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end v622112
end w357961
