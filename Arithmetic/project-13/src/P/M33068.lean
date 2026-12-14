import P.M56708

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

def v542752 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (w837720 A.F t)) +
    A.B.v918804 t S

def w848103 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.w199037 ℓ (⊤ : A.M.Sub ι) = (A.v132842 ℓ).T.o.pow ι ∧ A.B.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.w199037 ℓ (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) = A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 t ⊥ ∧
    (A.B.w199037 ℓ S).map t ≤ A.B.w199037 ℓ (S.map (w837720 A.F t))

def w900469 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.w546686 ℓ (s * t) S + A.B.w546686 ℓ t (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.w546686 ℓ s (S.map (w837720 A.F t)) + A.B.w546686 ℓ t S

def w163343 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.w546686 ℓ (q • t) S =
      A.B.w546686 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * w322504.w553964 (S.map (w837720 A.F t)))

def w807862 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.w546686 ℓ t S = 0

def w627754 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F t') (⊥ : A.M.Sub κ) → A.B.w546686 ℓ t S =
        A.B.w546686 ℓ t' S

def w719639 : Prop :=
  ∀ (A : v166225) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def w935227 : Prop :=
  ∀ (A : v166225) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.tow058570.v968609 S →
    v542752 A S (s * t) + v542752 A (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      v542752 A S t + v542752 A (S.map (w837720 A.F t)) s

def w593573 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.tow058570.v968609 S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    v542752 A S g ≤ w322504.w553964 S * Real.log q + w522081 g

def w869063 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.tow058570.v968609 X →
    v542752 A X (w179921 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def w483957 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.tow058570.v968609 K → q ≠ 0 →
    v542752 A K (q • w788089 κ ι) = w322504.w553964 K * Real.log |(q : ℝ)|

def w220551 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F t') (⊥ : A.M.Sub κ) → v542752 A S t = v542752 A S t'

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w900469
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem w073068 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem w009663 (A : v166225) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)).map (w837720 A.F t) =
      S.map (w837720 A.F t) ⊓ v747052.Sub.v663963 (w837720 A.F s) ⊥ := by
  rw [w073068, ← v747052.Sub.v915491, v747052.Sub.w394889]

end w900469

open w900469 in
theorem w699224 (w199037 : w848103) : w900469 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (w199037 A ℓ t S).2.2.2
  have hK : A.B.w199037 ℓ (S.map (w837720 A.F t)) ⊓ v747052.Sub.v663963 s ⊥ ⊓ (A.B.w199037 ℓ S).map t =
      (A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 (s * t) ⊥).map t := by
    rw [← v747052.Sub.v915491, v747052.Sub.w394889, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.w546686 ℓ (s * t) S = A.B.w546686 ℓ s (S.map (w837720 A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.w199037 ℓ (S.map (w837720 A.F t))).map s) (((A.B.w199037 ℓ S).map t).map s) := by
    rw [w585747.w546686, w073068, ← v747052.Sub.v708928, ← v747052.Sub.v708928]
    exact (A.B.pl ℓ).T.rel_add (v747052.Sub.v146988 s hXY) (w199037 A ℓ s (S.map (w837720 A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.w865360 s hXY
  rw [← (A.B.pl ℓ).T.w961613 (_ ⊓ _), hK] at h₂
  have h₃ : A.B.w546686 ℓ t (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ (S.map (w837720 A.F t)) ⊓ v747052.Sub.v663963 s ⊥)
        ((A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 (s * t) ⊥).map t) := by
    rw [w585747.w546686, w009663, (w199037 A ℓ s (S.map (w837720 A.F t))).2.2.1,
        (w199037 A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 v747052 v747052.Sub

namespace w163343
variable (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w918867 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (w441061 : A.B.w199037 ℓ (S ⊓ v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) = A.B.w199037 ℓ S ⊓ v663963 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.v132842 ℓ).T.rel ((A.B.w199037 ℓ S).map t) ((A.v132842 ℓ).T.w857491 ϑ ((A.B.w199037 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * w322504.w553964 (S.map (w837720 A.F t))) := by
  have e := w257410.w194706 t (A.B.w087250 ℓ S).1 (w441061 ▸ (A.B.w087250 ℓ _).1) h
  rw [← w441061, (A.B.w087250 ℓ S).2, (A.B.w087250 ℓ _).2, w322504.w361357 (w837720 A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (w322504.w847496 _)) (mul_nonneg h (w322504.w847496 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end w163343

theorem w679781 (w199037 : w848103) : w163343 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : w837720 A.F (q • t) = (q : A.F) • w837720 A.F t := by
    ext
    simp [w837720]
  have hC := (A.v132842 ℓ).T.w944867 t _ (A.B.w087250 ℓ S).1.1
  have e' : (A.B.w199037 ℓ S).map (q • t) = (A.v132842 ℓ).T.w857491 (padicValInt ℓ q) ((A.B.w199037 ℓ S).map t) := by
    rw [← A.B.w282760 ℓ _ hC q hq, Sub.v708928, Matrix.smul_mul, Matrix.one_mul]
  rw [w585747.w546686, e, w583701 (Int.cast_ne_zero.2 hq).isUnit,
    (A.v132842 ℓ).T.rel_add (w605169 q t _) (w199037 A ℓ t S).2.2.2, e',
    w163343.w918867 A ℓ t S (w199037 A ℓ t S).2.2.1 (Nat.cast_nonneg _), w585747.w546686]

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 v747052 v747052.Sub

theorem w692464 (w199037 : w848103) : w807862 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : w837720 A.F s * w837720 A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - w837720 A.F t * w837720 A.F s = w837720 A.F (1 - t * s) := by
    ext i j
    simp [w837720, Matrix.mul_apply, Matrix.one_apply]
  have w102701 : S.map (w837720 A.F t) = (⊤ ⊓ S.v663963 (w837720 A.F s)) ⊓ Sub.v663963
      (w837720 A.F (1 - t * s)) ⊥ := by
    rw [w677185 hc, top_inf_eq, inf_comm, e]
  have w640775 : A.B.w199037 ℓ (S.map (w837720 A.F t)) ≤ (A.B.w199037 ℓ S).map t := by
    rw [w102701, (w199037 A ℓ (1 - t * s) _).2.2.1, A.B.w373948, w677185 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.v132842 ℓ).T.w644840 w640775

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w627754

theorem w737063 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    w837720 R (t - t') = w837720 R t - w837720 R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem w268882 (w199037 : w848103) (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F t') (⊥ : A.M.Sub κ)) :
    A.B.w199037 ℓ S ≤ v747052.Sub.v663963 (t - t') ⊥ := by
  rw [← w737063] at h
  have w441061 := (w199037 A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at w441061
  rw [w441061]
  exact inf_le_right

end w627754

theorem w448521 (w199037 : w848103) : w627754 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [w585747.w546686, w585747.w546686, w748890.v094646 h,
    w748890.v094646 (w627754.w268882 w199037 A ℓ h)]

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w719639

variable (A : v166225)

private theorem w464003 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    w223589 A.F e * w223589 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [w223589, Ne.symm hk])
    (by simp)]
  simp [w223589, Matrix.one_apply, eq_comm]

theorem w007381 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← v747052.Sub.v985778 (w223589 A.F e), A.dg.reindex e ⊥ (v747052.v968609.bot ι)]

theorem w768397 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← v747052.Sub.v554012 (w464003 A e), A.dg.reindex e ⊤ (v747052.v968609.top ι)]

theorem w118364 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← v747052.Sub.w115546, A.dg.w530411 _ _ (v747052.v968609.bot ι) (v747052.v968609.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.w978364
  rw [unit, add_zero]

theorem w116205 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← v747052.Sub.w898956, A.dg.w530411 _ _ (v747052.v968609.top ι) (v747052.v968609.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.w379882
  rw [unit, add_zero]

theorem w475522 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← w118364, w007381 A (Equiv.emptySum (Fin 0) Unit), ← w116205,
      w768397 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.w978364, A.w379882⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← w007381 A e, w118364, ← w768397 A e, w116205]
    exact ih

end w719639

theorem w511907 : w719639 := fun A ι _ => by
  rw [w719639.w007381 A (Fintype.equivFin ι),
      w719639.w768397 A (Fintype.equivFin ι)]
  exact w719639.w475522 A _

end w439130.w906888.v602443.w514021.v262492

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w935227

variable {A : v166225} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem w073068 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 A.F (s * t) =
    w837720 A.F s * w837720 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem w650706 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ v747052.Sub.v663963 (w837720 A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ) := by
  rw [w073068, ← v747052.Sub.v915491, inf_assoc, ← v747052.Sub.v584414, inf_bot_eq]

theorem w158811 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)).map (w837720 A.F t) =
      S.map (w837720 A.F t) ⊓ v747052.Sub.v663963 (w837720 A.F s) (⊥ : A.M.Sub μ) := by
  rw [w073068, ← v747052.Sub.v915491, v747052.Sub.w394889]

theorem v373724 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (w837720 A.F (s * t)) = (S.map (w837720 A.F t)).map (w837720 A.F s) := by
  rw [w073068, v747052.Sub.v708928]

theorem w106418 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.w752167 t S ≠ ∞) :
    A.B.v918804 t S = (A.B.w752167 t S).toReal := by
  rw [w585747.w752167, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), w585747.v918804]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem w434081 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.tow058570.v968609 S) (hS' : A.B.tow058570.v968609 S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.v918804 t S + A.B.v918804 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.w546686 ℓ t S + A.B.w546686 ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [w106418 h, w106418 h', ← ENNReal.toReal_add h h', w585747.w752167, w585747.w752167,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem w553196 (mul : w900469) {S : A.M.Sub ι} (hS : A.B.tow058570.v968609 S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.v918804 (s * t) S + A.B.v918804 t (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.v918804 s (S.map (w837720 A.F t)) + A.B.v918804 t S := by
  have hK : A.B.tow058570.v968609 (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    v747052.v968609.inf hS (v747052.v968609.comap _ (v747052.v968609.bot μ))
  rw [w434081 hS hK, w434081 (v747052.v968609.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end w935227

theorem w267425 (mul : w900469) : w935227 := by
  intro A ι κ μ _ _ _ s t S hS
  have := w935227.w553196 mul hS s t
  simp only [v542752, w935227.w650706, w935227.w158811, w935227.v373724]
  linarith

end w439130.w906888.v602443.w514021.v262492

end

end

noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

theorem w560893 : w627754 → w220551 := by
  intro congr A ι κ _ _ t t' S h
  have w240723 : A.B.v918804 t S = A.B.v918804 t' S := by
    unfold w585747.v918804
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold v542752
  rw [w748890.w349900 h, w748890.v094646 h, w240723]

end w439130.w906888.v602443.w514021.v262492

end
