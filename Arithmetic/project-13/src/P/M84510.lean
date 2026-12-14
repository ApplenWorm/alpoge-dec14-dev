import P.M62652

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

namespace w497794

theorem w308687 (A : v166225) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.w546686 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') =
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.w199037 ℓ U ⊔ A.B.w199037 ℓ U') := by
  have cast : w837720 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [w585747.w546686, cast, A.B.w789482, v747052.Sub.w182493, v747052.Sub.v117787]

theorem w492011 (A : v166225) {U U' : A.M.Sub Unit} (hU : A.v968609 U) (hU' : A.v968609 U') :
    A.B.w752167 (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.w530411 U') ≠ ∞ :=
  A.dg.summable _ _ (v747052.v968609.w530411 hU hU')

theorem w760829 {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem v372974 {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end w497794

open w497794 in
theorem w010903 : w497794 := by
  intro A U U' hU hU'
  have h := w492011 A hU hU'
  simp only [w585747.w752167, w308687] at h
  exact ⟨w760829 h, v372974 h⟩

end w439130.w906888.v602443.w961244

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

theorem w163002 (h : w497794) : w858607 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.w640768 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.w640768 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold w585747.w628717 w585747.v759745
  linarith

end w439130.w906888.v602443.w961244

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961

namespace w738644

theorem w307412 {T : v556251} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.w899563 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.w899563 Y W,
    sup_comm X W, T.w513545 (le_sup_right : W ≤ Y ⊔ W) X]

end w738644

theorem w194071 : w738644 := by
  intro A ℓ a U U' ha
  have hY : A.B.w199037 ℓ (U ⊓ U') ≤ A.B.w199037 ℓ U := (A.B.w199037 ℓ).mono inf_le_left
  have hY' : A.B.w199037 ℓ (U ⊓ U') ≤ A.B.w199037 ℓ U' := (A.B.w199037 ℓ).mono inf_le_right
  have split := w738644.w307412 hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.v132842 ℓ).T.o)
  rw [A.B.w455992 ℓ a U ha, A.B.w455992 ℓ a _ ha] at split
  have finite : (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U)
      (A.B.w199037 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.v132842 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (w322504.w847496 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (w322504.w847496 _))] at real
  calc A.B.w928336 ℓ a U U'
      ≤ ((A.v132842 ℓ).T.rel (A.B.w199037 ℓ U)
          (A.B.w199037 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.v132842 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.v132842 ℓ).T.w895721 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * w919496.rel U U' := by
        rw [w919496.rel, w322504.w230914, w322504.w230914, mul_sub]
        linarith

end w439130.w906888.v602443.w961244

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

namespace w267140

theorem w169230 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem w964517 {A₀ : v746865} {F : Type} [Field F] [NumberField F] (B : w585747 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.w199037 ℓ U) (B.w199037 ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (w289466.w895721 _ _ le_sup_right)
  rw [B.w455992 ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end w267140

open w267140 in
theorem w981744 : w497794 → w267140 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold w585747.w928336 w585747.w640768
  exact w169230 (w927660.w859709 _ _ _ _)
    (w964517 A.B ℓ ha U V) (w964517 A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end w439130.w906888.v602443.w961244

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w625538
variable {T : v556251}

theorem w449074 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.w668624 X (X ⊓ Y') _).trans ?_
  rw [T.w961613, add_comm]
  exact add_le_add (T.w800780 X Y Y') le_rfl

theorem w104773 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (w391512 : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.w680505 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.w899563, T.w899563, ← sup_sup_distrib_right, T.w899563,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.w899563, ← w391512, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.w473026 le W)
  have w881442 := T.w668624 B (S ⊔ S') W
  rw [key, add_comm] at w881442
  exact (ENNReal.add_le_add_iff_right fin).1 w881442

end w625538

open w625538 in
theorem w548243 (hb : w968291) (h : w497794) : w625538 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.w455992 ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * w322504.w553964 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (w322504.w847496 S)
  have w391512 : (A.B.pl ℓ).T.rel (A.B.w199037 ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ U ⊓ A.B.w199037 ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, w322504.w863387]
  have w694825 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.w199037 ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.w895721 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.w668624 (A.B.w199037 ℓ V)
      ((A.B.w199037 ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.w199037 ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (w449074 _ _ _) (w104773 ((A.B.w199037 ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) w391512)))
  rw [← hb A ℓ U U'] at bound
  unfold w585747.w928336 w585747.w640768
  rw [← ENNReal.toReal_add (w694825 _ _) (w694825 _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨w694825 _ _, w694825 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨w694825 _ _, w694825 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end w439130.w906888.v602443.w961244

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 w439130.w906888

namespace w914694

private theorem w307412 {T : v556251} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.w899563 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.w899563, sup_comm B,
    T.w513545 le_sup_right]

private theorem w375209 {T : v556251} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := w307412 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.w644840 le_sup_left
  simpa only [zero, add_zero] using w927660.w859709 B S S' (S' ⊔ W)

end w914694

open w914694 in
theorem w538727 (h : w497794) : w914694 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.w199037 ℓ U' ≤ A.B.w199037 ℓ (U ⊔ U') := (A.B.w199037 ℓ).monotone le_sup_right
  have w550355 : A.B.w199037 ℓ U ≤ A.B.w199037 ℓ (U ⊔ U') := (A.B.w199037 ℓ).monotone le_sup_left
  have key := w375209 (S := A.B.w199037 ℓ U) le hc (w322504.w847496 U')
      (A.B.w455992 ℓ a (U ⊔ U') ha)
    (A.B.w455992 ℓ a U' ha)
  have w248586 : T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.w199037 ℓ U ⊔ A.B.w199037 ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have w085961 : T.rel (A.B.w199037 ℓ U) (A.B.w199037 ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.w473026 w550355 _).trans (T.w895721 _ le_sup_right))
    exact (A.B.w455992 ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨w085961, w248586⟩),
    ENNReal.toReal_add w085961 w248586] at key
  rw [w919496.w759258, w322504.w230914, w322504.w230914]
  exact key

end w439130.w906888.v602443.w961244

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888

namespace w132129

theorem w379824 (n : ℕ) :
    Real.log n = ∑ ℓ ∈ w075803.v232698.v928440 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem w660289 (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem w727703 {z : ℤ} (hz : z ≠ 0) : v023688 z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [v023688, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end w132129

open w132129 in
theorem w698540 : w132129 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have w463900 : w370835 a = ∑ ℓ ∈ w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [w370835, w727703 hz, w379824, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [w660289, mul_div_assoc]
  refine ⟨w463900, ?_⟩
  rw [w691912, w463900]
  by_cases hq : q ∈ w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have w573381 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [w660289]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, w573381]
    simp

end w439130.w906888.v602443.w961244

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

namespace w410790

theorem v508280 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end w410790

open w410790 in
theorem w831369 : w410790 := by
  intro le w474366 A q a U U' ha
  have hsum := (w474366 A.F q a ha).1
  have hrel : 0 ≤ w919496.rel U U' := w919496.w858848 U U'
  refine ⟨?_, ?_⟩
  · unfold w585747.w955899
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold w585747.w955899
    calc _ ≤ ∑ ℓ ∈ (w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                w919496.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (v508280 ℓ a) hrel)

end w439130.w906888.v602443.w961244

end

end
