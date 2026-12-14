module

public import P.M20071
import P.M07387

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.v996350
open v232698 (v928440)

def w021575 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem w365118 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ w021575 m ℓ := by
  unfold w021575; positivity
theorem w987527 {m : ℕ} (ℓ : v928440 m) : (0 : ℝ) < m.factorization ℓ.1 := 
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem w197251 {m : ℕ} (ℓ : v928440 m) : 0 < w021575 m ℓ.1 := 
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem w296429 {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : v928440 m, w021575 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [w021575, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (v928440 m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    v232698.v928440]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def v563462 {m : ℕ} (ℓ : v928440 m) : {c : ℝ // 0 < c} :=
  ⟨√(w021575 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (w197251 ℓ) (w987527 ℓ))⟩

variable (A : v746865)
abbrev w627257 (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).w907786 n = 0}
instance (ℓ : Nat.Primes) : v767560 (w627257 A ℓ) := (A.pl ℓ).w456682.v257266
def w405180 (m : ℕ) : Type := PiLp 2 fun ℓ : v928440 m => w016305 (v563462 ℓ) (w627257 A ℓ.1)
instance (m : ℕ) : MetricSpace (w405180 A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : v928440 m => w016305 (v563462 ℓ) (w627257 A ℓ.1)))
instance (m : ℕ) : v767560 (w405180 A m) :=
  inferInstanceAs (v767560 (PiLp 2 fun ℓ : v928440 m => w016305 (v563462 ℓ) (w627257 A ℓ.1)))

namespace w405180
variable {A} {m : ℕ}
def v724479 (p : w405180 A m) (ℓ : v928440 m) : A.X ℓ.1 := (show w627257 A ℓ.1 from WithLp.ofLp p ℓ).1
theorem w154326 (p : w405180 A m) (ℓ : v928440 m) : (A.pl ℓ.1).w907786 (p.v724479 ℓ) = 0 := 
  (show w627257 A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem w502172 {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).w907786 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).w907786 n = 0} := 
  ⟨A.w174101 ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : v928440 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).w907786 (n ℓ) = 0) : w405180 A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, w502172 (h ℓ)⟩ : w627257 A ℓ.1)
@[simp] theorem w430332 (n : ∀ ℓ : v928440 m, A.X ℓ.1) (h) (ℓ : v928440 m) :
    (mk n h).v724479 ℓ = n ℓ := rfl
theorem ext {p q : w405180 A m} (h : ∀ ℓ, p.v724479 ℓ = q.v724479 ℓ) : p = q := 
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem w375710 (p q : w405180 A m) :
    dist p q ^ 2 =
      ∑ ℓ : v928440 m, w021575 m ℓ.1 / m.factorization ℓ.1 * dist (p.v724479 ℓ) (q.v724479 ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(w021575 m ℓ.1 / m.factorization ℓ.1) * dist (p.v724479 ℓ) (q.v724479 ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (w365118 _ _) (w987527 ℓ).le)]
theorem w213450 (p q : w405180 A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : v928440 m) :
    (v767560.w281695 p q t).v724479 ℓ = v767560.w281695 (p.v724479 ℓ) (q.v724479 ℓ) t := 
  (congrArg Subtype.val (v767560.w879096 p q ht ℓ)).trans
    ((congrArg Subtype.val (v767560.w057232 (v563462 ℓ)
      (show w627257 A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).w456682.w257364 _ _ ht))
theorem w044953 (hm : 2 ≤ m) (p q : w405180 A m) :
    ∑ ℓ : v928440 m, w021575 m ℓ.1 * dist (p.v724479 ℓ) (q.v724479 ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : v928440 m =>
    w021575 m ℓ.1 * dist (p.v724479 ℓ) (q.v724479 ℓ)) fun ℓ _ => mul_pos (w197251 ℓ) (w987527 ℓ)
  rw [w296429 hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (w375710 p q).symm)
  field_simp [(w197251 ℓ).ne', (w987527 ℓ).ne'] <;> ring
def v481252 (g : w354531) (p : w405180 A m) : w405180 A m :=
  mk (fun ℓ => g • p.v724479 ℓ) fun ℓ => (A.w713460 ℓ.1 g _).1.trans (p.w154326 ℓ)
theorem w129485 (p : w405180 A m) : v481252 1 p = p := 
  w405180.ext fun ℓ => one_smul w354531 (p.v724479 ℓ)
theorem w873907 (g h : w354531) (p : w405180 A m) : v481252 (g * h) p = v481252 g (v481252 h p) := 
  w405180.ext fun ℓ => mul_smul g h (p.v724479 ℓ)
instance : MulAction w354531 (w405180 A m) where
  smul := v481252
  one_smul := w129485
  mul_smul := w873907
@[simp] theorem w573080 (g : w354531) (p : w405180 A m) (ℓ : v928440 m) :
    (g • p).v724479 ℓ = g • p.v724479 ℓ := rfl
theorem v904340 (g : w354531) : Isometry fun p : w405180 A m => g • p := 
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [w405180.w375710, w573080, _root_.dist_smul])
instance : IsIsometricSMul w354531 (w405180 A m) := ⟨v904340⟩
def v929462 : w405180 A m := mk (fun _ => v887503.o) fun ℓ => (A.pl ℓ.1).w464316
theorem w868741 (g : w354531) : g • (v929462 : w405180 A m) = v929462 := 
  w405180.ext fun ℓ => (A.w713460 ℓ.1 g v887503.o).2
def v885041 (y : A.M.F) : w405180 A m :=
  mk (fun ℓ => (A.pl ℓ.1).v885041 ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).w453492 _ 0).2.1
def b (y : A.M.F) (p : w405180 A m) : ℝ := ∑ ℓ : v928440 m, w021575 m ℓ.1 * (A.pl ℓ.1).b y (p.v724479 ℓ)

variable (hm : 2 ≤ m)

private theorem w892103 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).w110835 t 0, w560912.w352774]
include hm in
private theorem w554123 (a : ℝ) :
    ∑ ℓ : v928440 m, w021575 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← w296429 hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(w987527 ℓ).ne'] <;> ring
include hm in
private theorem w995829 (y y' : A.M.F) : dist (v885041 y : w405180 A m) (v885041 y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [w405180.w375710, ← w554123 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).w453492 _ _).1.trans ?_) 2) (div_nonneg (w365118 _ _) (w987527 ℓ).le)
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (w560912.w473092 (A.pl ℓ.1).w136977 y y') (w987527 ℓ).le
include hm in
private theorem w812682 (y : A.M.F) : dist (v885041 y : w405180 A m) v929462 = w903466.w225675 y.w219048 := by
  refine (pow_left_inj₀ dist_nonneg (w903466.w603083 _) two_ne_zero).1 ?_
  rw [w405180.w375710, ← w554123 hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).w128974 _).trans ?_)
  rw [w560912.w500733, w903466.w889675, NNReal.coe_natCast]
include hm in
private theorem w200129 (y y' : A.M.F) (p q : w405180 A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w044953 hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).w453492 y y').2.2.2.2 _ _ (p.w154326 ℓ)
    (q.w154326 ℓ)).trans (mul_le_mul_of_nonneg_right (w560912.w473092 (A.pl ℓ.1).w136977 y y')
    dist_nonneg)), w365118 m ℓ.1]
include hm in
private theorem w908617 (y z : A.M.F) : w903466.w530770 y.w219048 z.w219048 ≤ b y (v885041 z : w405180 A m) := by
  rw [← one_mul (w903466.w530770 y.w219048 z.w219048), ← w296429 hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (w365118 _ _))
  rw [← NNReal.coe_natCast, ← w903466.w659468, ← w560912.w500733]
  exact ((A.pl ℓ.1).w429547 y _).1
include hm in
private theorem w340980 (y : A.M.F) (p : w405180 A m) :
    dist p (v885041 y) ^ 2 ≤ dist p v929462 ^ 2 + w903466.w225675 y ^ 2 - 2 * b y p := by
  have := w560912.w257955 (A.pl default).w136977 y
  refine le_trans ?_
    (by nlinarith [w903466.w603083 y.w219048] : dist p v929462 ^ 2 + w903466.w225675 y.w219048 ^ 2 - 2 * b y p ≤ _)
  rw [w405180.w375710, w405180.w375710, ← w554123 hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).w429547 ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.w154326 ℓ)
  rw [w560912.w500733, w903466.w889675, w892103, NNReal.coe_natCast] at this
  simp only [v885041, v929462, w430332]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (w365118 _ _) (w987527 ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.v724479 ℓ) * div_mul_cancel₀ (w021575 m ℓ.1) (w987527 ℓ).ne'
private theorem w504797 (g : w354531) (y : A.M.F) : (v885041 (g • y) : w405180 A m) = g • v885041 y := 
  w405180.ext fun ℓ => (congrArg (A.pl ℓ.1).v885041 (A.tow058570.w527087 g _ y).symm).trans
    (A.w504797 ℓ.1 g _ 0 v887503.o).1
private theorem w144505 (y : A.M.F) : v767560.w496661 (b y : w405180 A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, w213450 p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).w144505 y (p.v724479 ℓ) (q.v724479 ℓ) t ht, w365118 m ℓ.1]
private theorem w462505 (y : A.M.F) : b y (v929462 : w405180 A m) = 0 := 
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).w206923 y)
private theorem w110835 (t : ℝ≥0) (y : A.M.F) (p : w405180 A m) : b (t • y) p = t * b y p := by
  simp only [b, w892103, Finset.mul_sum, mul_left_comm]
private theorem w115964 (g : w354531) (y : A.M.F) (p : w405180 A m) : b (g • y) (g • p) = b y p := 
  Finset.sum_congr rfl fun ℓ _ => congrArg (w021575 m ℓ.1 * ·) (A.w504797 ℓ.1 g 0 y (p.v724479 ℓ)).2
end w405180

def w767405 (m : ℕ) : w456370 A :=
  { P := w405180 A m, o := .v929462, w437800 := w405180.w868741, ν := w405180.v885041,
    b := w405180.b }

theorem w814765 {m : ℕ} (hm : 2 ≤ m) : (w767405 A m).v602443 := 
  ⟨w405180.w504797, w405180.w995829 hm, w405180.w812682 hm, w405180.w144505,
    w405180.w462505 (m := m), w405180.w110835, w405180.w115964, w405180.w200129 hm,
    w405180.w908617 hm,
    w405180.w340980 hm⟩
end w357961.w075803.v996350
