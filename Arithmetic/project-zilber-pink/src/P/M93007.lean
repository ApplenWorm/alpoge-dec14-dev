import Mathlib
import P.M62824
import P.M81519
import P.M91288
import P.M13907
import P.M54329
import P.M04305

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.C.w066518

open Polynomial WeierstrassCurve.Affine w733392.V.w953727

noncomputable section

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

def v560712 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (T : (w651222 l).toAffine.Point) :
    w131897[X] :=
  ∏ T' ∈ (w713356 l C).toFinset.erase T, (X - Polynomial.C (w972207 T'))

def v720774 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (T : (w651222 l).toAffine.Point) :
    w131897[X] :=
  ∏ T' ∈ ((w713356 l C).toFinset.erase T).erase (-T), (X - Polynomial.C (w972207 T'))

def w340883 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (a : w131897) : w131897 :=
  a + ∑ T ∈ (w713356 l C).toFinset,
    ((derivative (f l)).eval (w972207 T) / (a - w972207 T) + 2 * (f l).eval (w972207 T) / (a - w972207 T) ^ 2)

def v599993 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (a : w131897) : w131897 :=
  1 + ∑ T ∈ (w713356 l C).toFinset,
    (-((derivative (f l)).eval (w972207 T) / (a - w972207 T) ^ 2) - 4 * (f l).eval (w972207 T) / (a - w972207 T) ^ 3)

def w153357 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] : w131897[X] :=
  (X - Polynomial.C (w340883 l C 0)) * w962158 l C +
    ∑ T ∈ (w713356 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (w972207 T)) * v560712 l C T +
        Polynomial.C (2 * (f l).eval (w972207 T)) * v720774 l C T)

theorem w581711 (l : w131897) (T : (w651222 l).toAffine.Point) (h : -T = T) : (f l).eval (w972207 T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [w972207, w466378]
  · rw [Point.neg_some, Point.some.injEq, w213485.w668022] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := w213485.v294300 l hxy
    rw [hy] at he
    simp only [w972207, w466378, v150566] at he ⊢
    linear_combination -he

theorem w054182 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (T : (w651222 l).toAffine.Point) (hT : T ∈ (w713356 l C).toFinset) :
    (X - Polynomial.C (w972207 T)) * v560712 l C T = w962158 l C := by
  rw [v560712, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (w972207 T')) hT, w066518.w549329]

theorem w964876 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (T : (w651222 l).toAffine.Point) (hT : T ∈ (w713356 l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (w972207 T)) ^ 2 * v720774 l C T = w962158 l C := by
  have hm : -T ∈ (w713356 l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [w936675] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (w972207 T'))) hm
  rw [← w054182 l C T hT, v560712, ← e, v720774, w207395]
  ring

theorem w328443 (D D' u p1 w087246 p2 w105579 d e : w131897) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * w087246 = D')
    (w341115 : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * w105579 = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * w087246 + 2 * e * w105579 = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have w094685 : w087246 * u = u * w087246 := by ring
  rcases w341115 with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have w423175 : w105579 * u ^ 2 = u * w087246 - p1 := by linear_combination h4 - 2 * hp2
    have w720830 : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have w651116 : w105579 = (u * w087246 - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact w423175
    rw [w720830, w651116]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem w307718 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w962158 l C).Monic ∧ (w962158 l C).natDegree = (w713356 l C).toFinset.card := by
  rw [w066518.w549329]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem w722275 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (T : (w651222 l).toAffine.Point) :
    (v560712 l C T).natDegree ≤ (w713356 l C).toFinset.card ∧
      (v720774 l C T).natDegree ≤ (w713356 l C).toFinset.card := by
  constructor
  · rw [v560712, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [v720774, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem w055998 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w153357 l C).Monic ∧ (w153357 l C).natDegree = (w713356 l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := w307718 l C
  have hlead : ((X - Polynomial.C (w340883 l C 0)) * w962158 l C).Monic := (monic_X_sub_C _).mul hm
  have w760782 : ((X - Polynomial.C (w340883 l C 0)) * w962158 l C).natDegree =
      (w713356 l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (w713356 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (w972207 T)) * v560712 l C T +
        Polynomial.C (2 * (f l).eval (w972207 T)) * v720774 l C T)).natDegree ≤
        (w713356 l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := w722275 l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (w713356 l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (w972207 T)) * v560712 l C T +
        Polynomial.C (2 * (f l).eval (w972207 T)) * v720774 l C T)).degree <
        ((X - Polynomial.C (w340883 l C 0)) * w962158 l C).degree := by
    apply degree_lt_degree
    rw [w760782]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [w153357, natDegree_add_eq_left_of_degree_lt hlt, w760782]

theorem w002513 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (a : w131897) :
    (w962158 l C).eval a = ∏ T ∈ (w713356 l C).toFinset, (a - w972207 T) := by
  rw [w066518.w549329, eval_prod]
  simp

theorem w498996 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (a : w131897)
    (T : (w651222 l).toAffine.Point) (hT : T ∈ (w713356 l C).toFinset) (hu : a - w972207 T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (w972207 T)) * v560712 l C T +
        Polynomial.C (2 * (f l).eval (w972207 T)) * v720774 l C T).eval a =
      (w962158 l C).eval a * ((derivative (f l)).eval (w972207 T) / (a - w972207 T) +
        2 * (f l).eval (w972207 T) / (a - w972207 T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (w972207 T)) * v560712 l C T +
        Polynomial.C (2 * (f l).eval (w972207 T)) * v720774 l C T)).eval a =
      (derivative (w962158 l C)).eval a * ((derivative (f l)).eval (w972207 T) / (a - w972207 T) +
        2 * (f l).eval (w972207 T) / (a - w972207 T) ^ 2) +
      (w962158 l C).eval a * (-((derivative (f l)).eval (w972207 T) / (a - w972207 T) ^ 2) -
        4 * (f l).eval (w972207 T) / (a - w972207 T) ^ 3) := by
  have e1 := w054182 l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have w341115 : ((a - w972207 T) ^ 2 * (v720774 l C T).eval a = (w962158 l C).eval a ∧
      2 * (a - w972207 T) * (v720774 l C T).eval a + (a - w972207 T) ^ 2 * (derivative (v720774 l C T)).eval a =
        (derivative (w962158 l C)).eval a) ∨ (f l).eval (w972207 T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (w581711 l T hn)
    · left
      have e2 := w964876 l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := w328443 _ _ _ _ _ _ _ ((derivative (f l)).eval (w972207 T)) ((f l).eval (w972207 T)) hu
    h1 h2 w341115
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem w164629 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (a : w131897)
    (ha : ∀ T ∈ (w713356 l C).toFinset, a - w972207 T ≠ 0) :
    (w153357 l C).eval a = (w962158 l C).eval a * (w340883 l C a - w340883 l C 0) ∧
      (derivative (w153357 l C)).eval a =
        (derivative (w962158 l C)).eval a * (w340883 l C a - w340883 l C 0) + (w962158 l C).eval a * v599993 l C a := by
  have key := fun T hT => w498996 l C a T hT (ha T hT)
  constructor
  · rw [w153357, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, w340883]
    ring
  · rw [w153357, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, w340883, v599993, sub_zero, one_mul]
    ring

theorem w617713 (l : w131897) (hl : l ≠ 0) : -v994369 l hl = v994369 l hl := by
  rw [v994369, Point.neg_some, Point.some.injEq, w213485.w668022]
  simp

theorem w322326 (l : w131897) (P : (w651222 l).toAffine.Point) : V.w281531 (-P) = -V.w281531 P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.w281531 (-(0 : (w651222 l).toAffine.Point)) = -V.w281531 (0 : (w651222 l).toAffine.Point)
    rw [neg_zero]
    show (0 : w131897) = -0
    simp
  · rw [Point.neg_some]
    simp [V.w281531, w651222]

theorem w603021 (l : w131897) (P : (w651222 l).toAffine.Point) (h : V.w281531 P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.w281531] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, w213485.w668022]
    simp

theorem w421543 (l : w131897) (P Q : (w651222 l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : w972207 P = w972207 Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, w223984, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨w838305, y2, h2⟩
  · exact absurd rfl hQ
  simp only [w972207] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem w291975 (l : w131897) (P : (w651222 l).toAffine.Point) : w972207 (V.w910061 l w131897 P) = w972207 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem w387363 (l : w131897) (P : (w651222 l).toAffine.Point) : V.w281531 (V.w910061 l w131897 P) = V.w281531 P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem w019113 (l : w131897) : Function.Injective (V.w910061 l w131897) := Point.map_injective _

theorem w320483 (l : w131897) (hl : l ≠ 0) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), V.w281531 (v994369 l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (w651222 l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.w281531 (v994369 l hl + -T))
    (g := fun T => V.w281531 (v994369 l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.w281531 (v994369 l hl + -T) = -V.w281531 (v994369 l hl + T) := fun T => by
    rw [← w322326, neg_add, w617713]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : w131897) * ∑ T ∈ (Set.toFinite (C : Set (w651222 l).toAffine.Point)).toFinset,
      V.w281531 (v994369 l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem w213556 (x : w131897) : algebraMap w131897 w131897 x = x := rfl

theorem w149779 (l : w131897) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (he : v994369 l hl ∉ C) (U : (w651222 l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (w713356 l C).toFinset, w972207 (v994369 l hl + U) - w972207 T ≠ 0) ∧
      w340883 l C (w972207 (v994369 l hl + U)) =
        ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), w972207 (v994369 l hl + T) -
          ∑ T ∈ (w713356 l C).toFinset, w972207 T ∧
      (-U ≠ U → v599993 l C (w972207 (v994369 l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.w910061 l w131897 (v994369 l hl + U) ≠ V.w910061 l w131897 T := by
    intro T hT h
    apply he
    have h' := w019113 l h
    have : v994369 l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := w355885 l C _ hSC
  have ha : ∀ T ∈ (w713356 l C).toFinset, w972207 (v994369 l hl + U) - w972207 T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [w291975, w213556] using this
  have hrep := w459776 l C (w972207 (V.w910061 l w131897 (v994369 l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.v944032
  have hx := w497583 l hl h1 C _ hSC
  have hy := V.w191548 w131897 l hl h1 C w131897 _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (w651222 l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g (v994369 l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g (v994369 l hl + T) := by
    intro M _ g
    have := w581851 l C U hU (fun P => g (v994369 l hl + P))
    simpa [add_assoc] using this
  have w773264 : ∀ T, V.w910061 l w131897 (v994369 l hl + U) + V.w910061 l w131897 T = V.w910061 l w131897 (v994369 l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [w773264, w291975, w387363, w213556] at ev hx hy
  rw [tr (fun P => w972207 P)] at hx
  rw [tr (fun P => V.w281531 P), w320483] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, w340883]
  · intro hn
    have hy0 : V.w281531 (v994369 l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := w603021 l _ h0
      rw [neg_add, w617713] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, v599993]

theorem w714628 (l : w131897) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (w651222 l).toAffine.Point)
    [Finite C] (he : v994369 l hl ∉ C) :
    (∀ T ∈ (w713356 l C).toFinset, 0 - w972207 T ≠ 0) ∧
    v599993 l C 0 * ∏ T ∈ (w713356 l C).toFinset, (0 - w972207 T) =
      ∏ T ∈ (w713356 l C).toFinset, (0 - w972207 (v994369 l hl + T)) := by
  set w201609 := (Set.toFinite (C : Set (w651222 l).toAffine.Point)).toFinset with w042412
  have hCf : ∀ U, U ∈ w201609 ↔ U ∈ C := by simp [w201609]
  have hCs : w201609.erase 0 = (w713356 l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, w936675, and_comm]
  have hx0 : w972207 (v994369 l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, w961853, -⟩ := w149779 l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 w961853
  obtain ⟨w295639, w795580⟩ := w055998 l C
  have hpn0 : w153357 l C ≠ 0 := w295639.ne_zero
  set g : (w651222 l).toAffine.Point → w131897 := fun U => w972207 (v994369 l hl + U) with hg
  have w183632 : ∀ U ∈ C, v994369 l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : w201609.val.map g ≤ (w153357 l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ w647341 ∈ C, a = g w647341
    · obtain ⟨w647341, w416294, rfl⟩ := hex
      obtain ⟨haU, hvU, w616946⟩ := w149779 l hl h1 C he w647341 w416294
      have hpe := w164629 l C (g w647341) haU
      have w432456 : (w153357 l C).IsRoot (g w647341) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← w961853, sub_self, mul_zero]
      have hsub : w201609.filter (fun U => g w647341 = g U) ⊆ {w647341, -w647341} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases w421543 l _ _ (w183632 U hU.1) (w183632 w647341 w416294) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, w617713] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g w647341 = g U) w201609.val).card ≤ ({w647341, -w647341} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -w647341 = w647341
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr w432456)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have w197245 : (derivative (w153357 l C)).IsRoot (g w647341) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← w961853, sub_self, mul_zero, w616946 hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨w432456, w197245⟩)
    · have : Multiset.filter (fun U => a = g U) w201609.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have w326314 : (0 : (w651222 l).toAffine.Point) ∈ w201609 := (hCf 0).mpr C.zero_mem
  have w974414 : w201609.card = (w713356 l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem w326314]
    have := Finset.card_pos.mpr ⟨0, w326314⟩
    omega
  have hroots : w201609.val.map g = (w153357 l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, w974414, ← w795580]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq w295639
    (by rw [← hroots, Multiset.card_map, Finset.card_val, w974414, w795580])
  rw [← hroots, Multiset.map_map] at hfac
  have w728137 : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) w201609.val).prod =
      X * ∏ T ∈ (w713356 l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ w201609, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase w201609 (fun U => X - Polynomial.C (g U)) w326314, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (w164629 l C 0 ha0).2
  rw [← hfac, w728137, sub_self, mul_zero, zero_add, w002513] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end w733392.C.w066518

namespace w733392.C

open Polynomial w733392.V.w953727 w733392.C.w066518

theorem w685552 : w218839 := by
  intro w131897 _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := w714628 l hl h1 C he
  have w713276 : ∀ T ∈ (w713356 l C).toFinset, w972207 T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have w254445 : ∀ T ∈ (w713356 l C).toFinset, w972207 (T + v994369 l hl) = l / w972207 T := by
    intro T hT
    rw [w936675] at hT
    exact w633195 w131897 l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (w713356 l C).toFinset, (0 - w972207 T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : v599993 l C 0 = ∏ T ∈ (w713356 l C).toFinset, (l / w972207 T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, w254445 T hT]
    have := w713276 T hT
    field_simp
    ring
  rw [w066518.w718088, ← hw, v599993, finsum_mem_eq_finite_toFinset_sum _ (w713356 l C), v323729]
  have key : ∀ T ∈ (w713356 l C).toFinset,
      l * (-((derivative (f l)).eval (w972207 T) / (0 - w972207 T) ^ 2) - 4 * (f l).eval (w972207 T) / (0 - w972207 T) ^ 3) =
        l + (2 * v150566 l * w972207 (T + v994369 l hl) + 3 * w972207 (T + v994369 l hl) ^ 2) := by
    intro T hT
    rw [w254445 T hT, w466378, w690934, v150566]
    have := w713276 T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end w733392.C
