import P.M35333
import P.M13222
import P.M56708
import P.M86677
import P.M57646

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w935062

theorem w681185 (N : ℤ) : (w353126.v272779 N).det = 1 := by
  simp [w353126.v272779, Matrix.det_fin_two_of]

theorem w102778 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    v232916 (w353126.v272779 N) ≤ H := by
  unfold v232916
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [w353126.v272779]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem w805585 {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => w837720 F (w353126.v272779 (N v)) 0 0 * w837720 F
        (w353126.v272779 (N w)) 0 1 ≠
      w837720 F (w353126.v272779 (N v)) 0 1 * w837720 F (w353126.v272779 (N w)) 0 0 := by
  intro v w hvw h
  simp [w353126.v272779, w837720] at h
  exact hvw (hN h).symm

end w935062

open w935062 in
theorem w101694 : w935062 := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => w837720 A.F (w353126.v272779 (N v))
                  det := fun v => by rw [← Int.cast_det, w681185, Int.cast_one]; exact one_ne_zero
                  w560302 := w805585 hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  w858857 := fun v => w353126.v272779 (N v)
                  cast := fun _ => rfl
                  one := fun v => w681185 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => w102778 (hle v) hH }
           w858857 := fun _ => rfl
           w501155 := fun _ => rfl
           range := fun _ => rfl
           w634693 := rfl
           inj := hN
           le := hle }⟩

end w439130.w906888.v602443

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w504114

theorem w789196 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem w647450 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : A.F × A.F} (hp : E.w932892 p) (a : ℝ) :
    A.v957260 ((E.v892529 p).step a) = ∑ j ∈ Finset.range (2 * E.w492462),
      (Set.Ioc ((E.w492462 : ℝ) - j - 1) (E.w492462 - j)).indicator
        (fun _ => A.v957260 ((E.w915440 (j + 1)).map (w781849 p (j + 1)))) a := by
  rw [E.w542641 hp]
  simp only [Set.indicator_apply, w789196]
  have hidx : E.v498322 a = ((E.w492462 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.v498322 a = e at hidx ⊢
  by_cases h1 : (E.w492462 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), v747052.Sub.w791961 (E.w915440 0) ⊥,
        v747052.Sub.v985778,
      A.w978364]
  by_cases h2 : ⌈a⌉ ≤ -(E.w492462 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.w254140 hp (by omega), A.w379882]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end w504114

open w504114 in
theorem w419094 : w504114 := by
  intro A k E p hp
  rw [v166225.D, funext (w647450 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end w439130.w906888.v602443.w514021

end

end

noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w439130.w906888 w439130.w906888.w682013

theorem w266425 : w065523 := by
  intro A S
  rw [v747052.Sub.w791961 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.w530411 ⊥ ⊥ (v747052.v968609.bot _) (v747052.v968609.bot _), v747052.Sub.w115546]
  have w063764 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (v747052.v968609.bot _), v747052.Sub.v985778]
  linarith

end w439130.w906888.v602443.w514021

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w357961.w904492 Polynomial

namespace w511547

variable {K : Type} [Field K]

def w139599 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem w989395 (e : ℕ) : w223589 K (w139599 e).symm * w223589 K
    (w139599 e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, w223589, Matrix.one_apply, eq_comm]

theorem w863662 (e : ℕ) : w223589 K (w139599 e) * w223589 K
    (w139599 e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, w223589, Matrix.one_apply, eq_comm]

theorem w426700 (e : ℕ) :
    w837720 K (w179921 Unit (Fin e)) * w223589 K (w139599 e) = w781849 ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, w179921, w223589, w139599, w781849, w837720]

theorem w036713 (e : ℕ) :
    w223589 K (w139599 e).symm * w837720 K (w788089 Unit (Fin e)) = w271316 (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, w788089, w223589, w139599, w271316, w837720, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem w314182 (a : K) (n : ℕ) (i j : Fin n) :
    w741098 (w453264 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [w741098, w881701, w453264]

theorem w167430 (a : K) (n : ℕ) :
    w741098 (w453264 a) n * w741098 (w453264 (-a)) n = 1 := by
  rw [← w582074, ← w593872 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w453264]

theorem w820034 (a : K) (n : ℕ) :
    w741098 (w453264 (-a)) n * w741098 (w453264 a) n = 1 := by
  simpa using w167430 (-a) n

theorem w972376 (a : K) (e : ℕ) :
    w741098 (w453264 a) (e + 1) * w271316 (1 : K) 0 e = w271316 1 a e * w741098 (w453264 a) e := by
  ext i j
  have w795580 : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (w741098 (w453264 a) (e + 1) * w271316 (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [w314182, w271316]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [w271316, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) w795580, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w314182, w132857, w165934, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end w511547

open w511547

theorem w581462 : w511547 := by
  intro A k E s hs e
  have hσ : ∀ n, v341367 (w741098 (w453264 s) n) = w741098 (w453264 (s : A.F)) n := by
    intro n
    rw [v341367, w902598]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w453264]
  have w640338 : ∀ n, A.B.tow058570.v968609 (E.w915440 n) :=
      fun n => (E.w686196 (fun v => (E.fin v).2) n n).2
  have w815498 : A.B.tow058570.v968609 (w903616 E s (e + 1)) := v747052.v968609.map _ (w640338 _)
  have w696054 : A.B.tow058570.v968609 ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))) :=
    v747052.v968609.map _ w815498
  have w469651 := A.dg.cut _ w696054
  have w795422 := A.dg.reindex (w139599 e) _ w815498
  have w240723 : 0 ≤ A.B.v918804 (w179921 Unit (Fin e))
      ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have w770440 : ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))).map
      (w837720 A.F (w179921 Unit (Fin e))) =
      (E.w915440 (e + 1)).map (w781849 ((s : A.F), 1) (e + 1)) := by
    rw [w903616, hσ, v747052.Sub.v708928, v747052.Sub.v708928, w426700, w911748]
    simp [w453264]
  have hoff : E.w932892 (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [w904492.v999155.v957874] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have w947021 : ((w903616 E s (e + 1)).map (w223589 A.F (w139599 e))).v663963
      (w837720 A.F (w788089 Unit (Fin e))) =
      w903616 E s e := by
    rw [v747052.Sub.w922803 (w863662 e) (w989395 e), v747052.Sub.v915491,
      w036713, w903616, w903616, hσ, hσ,
      v747052.Sub.w922803 (w167430 _ _) (w820034 _ _),
      v747052.Sub.w922803 (w167430 _ _) (w820034 _ _),
      v747052.Sub.v915491, w972376, ← v747052.Sub.v915491, w904492.v999155.w933833 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [w795422, w770440, w947021, hcard] at w469651
  unfold v166225.v957260
  linarith

end w439130.w906888.v602443.w514021

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w622358

variable {F : Type} [Field F] [NumberField F]

theorem w510427 {R : Type} [CommRing R] (s : R) : w453264 s * w453264 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w453264, Matrix.mul_apply, Fin.sum_univ_two]

theorem w363370 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (w741098 (w453264 s) e).mulVec := by
  have h : w741098 (w453264 (-s)) e * w741098 (w453264 s) e = 1 := by
    rw [← w582074, w510427, w593872]
  intro v w hvw
  have := congrArg (w741098 (w453264 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem w760553 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem w518527 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    w168457 (w741098 (w453264 s) e k i) ≤ e * (Real.log 2 + w168457 s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have w023342 : w741098 (w453264 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    w339620.w073339 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have w462571 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((w741098 (w453264 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [w023342]
    refine (w760553 s _ _ _).trans ?_
    exact mul_le_mul hch w462571 (pow_nonneg (house_nonneg _) _) (by positivity)
  have w463900 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at w463900
  unfold w168457
  rw [← hm]
  linarith

end w622358

theorem w615126 : w622358 := by
  intro A s e S hS
  have h := A.dg.w120347 (w741098 (w453264 s) e) S (e * (Real.log 2 + w168457 s)) hS
    (w622358.w363370 s e) (w622358.w518527 s e)
  rwa [Fintype.card_fin] at h

end w439130.w906888.v602443.w514021

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w986043

theorem w858472 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    w837720 K (w179921 ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [w179921, Matrix.one_apply, eq_comm]

theorem w587367 (m : ℕ) : m * Real.log 2 ≤ w894435 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [w894435]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end w986043

open w986043 in
theorem w484033 : w986043 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := w982506.v076777 (w837720 A.F t) Λ
  have hX : A.B.tow058570.v968609 X :=
    v747052.v968609.inf (v747052.v968609.w530411 (v747052.v968609.top ι) hΛ) (v747052.v968609.comap _ (v747052.v968609.bot κ))
  have cut := A.dg.cut X hX
  have w428092 : X.map (w837720 A.F (w179921 ι κ)) = Λ.v663963 (w837720 A.F t) := by
    rw [w858472]; exact w982506.w718283 _ _
  have hbot : A.dg.deg (X.v663963 (w837720 A.F (w788089 ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (v747052.v968609.comap _ hX)
  have w240723 : 0 ≤ A.B.v918804 (w179921 ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have w575453 := w587367 (Fintype.card ι + Fintype.card κ)
  rw [w428092, Fintype.card_sum] at cut
  push_cast at w575453 cut
  linarith

end w439130.w906888.v602443.w514021

end

end
