import Mathlib
import P.M62824
import P.M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace w733392.V.w953727

open Polynomial

noncomputable section

section w851393

universe u

variable {w131897 : Type u} [Field w131897]

theorem w758125 : Function.Injective (algebraMap w131897[X] (RatFunc w131897)) :=
  IsFractionRing.injective w131897[X] (RatFunc w131897)

theorem w931142 {q : w131897[X]} (hq : q ≠ 0) : algebraMap w131897[X] (RatFunc w131897) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem w203418 (p q : w131897[X]) (hq : q ≠ 0) :
    p * (algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q).denom =
      (algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q).num * q := by
  set z := algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap w131897[X] (RatFunc w131897) z.num / algebraMap w131897[X] (RatFunc w131897) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (w931142 hd) (w931142 hq)] at e
  apply w758125
  simp only [map_mul]
  linear_combination -e

theorem w093820 (p q : w131897[X]) (hq : q ≠ 0) :
    w053562 (algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q) =
      algebraMap w131897[X] (RatFunc w131897) (derivative p * q - p * derivative q) /
        algebraMap w131897[X] (RatFunc w131897) q ^ 2 := by
  have h1 := w203418 p q hq
  set z := algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap w131897[X] (RatFunc w131897)) h1
  have H2 := congrArg (algebraMap w131897[X] (RatFunc w131897)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold w053562
  rw [div_eq_div_iff (pow_ne_zero 2 (w931142 hd)) (pow_ne_zero 2 (w931142 hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap w131897[X] (RatFunc w131897) z.denom * algebraMap w131897[X] (RatFunc w131897) q)) * H2 +
    (algebraMap w131897[X] (RatFunc w131897) (derivative z.denom) * algebraMap w131897[X] (RatFunc w131897) q +
      algebraMap w131897[X] (RatFunc w131897) (derivative q) * algebraMap w131897[X] (RatFunc w131897) z.denom) * H1

theorem w958458 {L : Type u} [Field L] (φ : w131897 →+* L) (a : L) (p q : w131897[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := w203418 p q w190203
  set z := algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def w557519 {L : Type u} [Field L] (φ : w131897 →+* L) (a : L) (z : RatFunc w131897) (v w : L) : Prop :=
  ∃ p q : w131897[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap w131897[X] (RatFunc w131897) p / algebraMap w131897[X] (RatFunc w131897) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem w557519.v944032 {L : Type u} [Field L] {φ : w131897 →+* L} {a : L} {z : RatFunc w131897} {v w : L}
    (h : w557519 φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (w053562 z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have w190203 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨w958458 φ a p q hq, ?_⟩
  rw [w093820 p q w190203, ← map_pow, w958458 φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem w557519.add {L : Type u} [Field L] {φ : w131897 →+* L} {a : L} {w617143 w020316 : RatFunc w131897} {v1 w247127 v2 w187560 : L}
    (h1 : w557519 φ a w617143 v1 w247127) (h2 : w557519 φ a w020316 v2 w187560) : w557519 φ a (w617143 + w020316) (v1 + v2) (w247127 + w187560) := by
  obtain ⟨p1, w087246, w094685, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, w105579, w423175, rfl, rfl, rfl⟩ := h2
  have w511248 : w087246 ≠ 0 := by rintro rfl; simp at w094685
  have w121752 : w105579 ≠ 0 := by rintro rfl; simp at w423175
  refine ⟨p1 * w105579 + p2 * w087246, w087246 * w105579, by rw [eval₂_mul]; exact mul_ne_zero w094685 w423175, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (w931142 w511248) (w931142 w121752)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem w557519.v665726 {L : Type u} [Field L] (φ : w131897 →+* L) (a : L) : w557519 φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem w557519.v078602 {L : Type u} [Field L] {φ : w131897 →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc w131897) (v w : ι → L) (h : ∀ i ∈ s, w557519 φ a (z i) (v i) (w i)) :
    w557519 φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w557519.v665726 φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end w851393

end

end w733392.V.w953727

namespace w733392.V.w953727

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {w131897 : Type u} [Field w131897]

theorem w257257 (c : w131897) : (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) ≠ 0 := by
  have : RatFunc.X - algebraMap w131897 (RatFunc w131897) c = algebraMap w131897[X] (RatFunc w131897) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact w931142 (X_sub_C_ne_zero c)

theorem w455304 (c : w131897) (E : w131897[X]) (S1 w649985 : RatFunc w131897) (hE : E ≠ 0)
    (h1 : algebraMap w131897[X] (RatFunc w131897) (derivative E) / algebraMap w131897[X] (RatFunc w131897) E = S1)
    (h2 : algebraMap w131897[X] (RatFunc w131897) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap w131897[X] (RatFunc w131897) E ^ 2 = -w649985) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap w131897[X] (RatFunc w131897) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap w131897[X] (RatFunc w131897) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) + S1 ∧
    algebraMap w131897[X] (RatFunc w131897) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap w131897[X] (RatFunc w131897) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) ^ 2 + w649985) := by
  have hu := w257257 c
  have w939143 := w931142 hE
  have hxu : algebraMap w131897[X] (RatFunc w131897) (X - Polynomial.C c) =
      RatFunc.X - algebraMap w131897 (RatFunc w131897) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem v601342 {ι : Type*} (s : Finset ι) (c : ι → w131897) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap w131897[X] (RatFunc w131897) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap w131897[X] (RatFunc w131897) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (c i)) ∧
    algebraMap w131897[X] (RatFunc w131897) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap w131897[X] (RatFunc w131897) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact w455304 (c i) _ _ _ hE h1 h2

end LogDeriv

end

end w733392.V.w953727

namespace w733392.V.w953727

open Polynomial

noncomputable section

section w855304

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]

theorem w713356 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w571884 l C).Finite :=
  (Set.toFinite (C : Set (w651222 l).toAffine.Point)).sdiff

theorem v323729 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    v121985 l C = (w713356 l C).toFinset.card + 1 := by
  unfold v121985
  rw [← Set.ncard_eq_toFinset_card _ (w713356 l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem w937087 (l : w131897) : algebraMap w131897[X] (RatFunc w131897) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap w131897 (RatFunc w131897) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem w459826 (l : w131897) : algebraMap w131897[X] (RatFunc w131897) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap w131897 (RatFunc w131897) l) * RatFunc.X +
      algebraMap w131897 (RatFunc w131897) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem w466378 (l c : w131897) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem w690934 (l c : w131897) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem w118208 (l c : w131897) :
    algebraMap w131897 (RatFunc w131897) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) +
      2 * algebraMap w131897 (RatFunc w131897) ((f l).eval c) /
        (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) ^ 2 =
    RatFunc.X - algebraMap w131897 (RatFunc w131897) c -
      algebraMap w131897[X] (RatFunc w131897) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) c)) +
      2 * algebraMap w131897[X] (RatFunc w131897) (f l) *
        (1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) ^ 2) := by
  have hu := w257257 c
  rw [w937087, w459826, w466378, w690934]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end w855304

end

end w733392.V.w953727

namespace w733392.V.w953727

open Polynomial

noncomputable section

theorem w371950 {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] : (v121985 l C : RatFunc w131897) ≠ 0 := by
  rw [← map_natCast (algebraMap w131897 (RatFunc w131897))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [v323729 l C]; exact Nat.succ_ne_zero _

end

end w733392.V.w953727

namespace w733392.V

open Polynomial w733392.V.w953727

theorem w806826 : w531274 := by
  intro w131897 _ _ _ l C _
  have hfin := w713356 l C
  have hn := w371950 l C
  obtain ⟨hD, hD1, w750152⟩ := v601342 hfin.toFinset (fun T => w972207 T)
  have w547519 : w962158 l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (w972207 T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have w043832 : w156585 l C = (1 / (v121985 l C : RatFunc w131897)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) := by
    rw [← hD1, w156585, w547519]
    field_simp
  have w453403 : w053562 (w156585 l C) = (1 / (v121985 l C : RatFunc w131897)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) ^ 2 := by
    rw [← w750152]
    have e : w156585 l C = algebraMap w131897[X] (RatFunc w131897)
        (Polynomial.C (1 / (v121985 l C : w131897)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (w972207 T)))) /
        algebraMap w131897[X] (RatFunc w131897) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (w972207 T))) := by
      rw [w156585, w547519, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, w093820 _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ w571884 l C,
      (algebraMap w131897 (RatFunc w131897) ((derivative (f l)).eval (w972207 T)) /
          (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) +
        2 * algebraMap w131897 (RatFunc w131897) ((f l).eval (w972207 T)) /
          (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) ^ 2) =
      (hfin.toFinset.card : RatFunc w131897) * RatFunc.X -
        algebraMap w131897 (RatFunc w131897) (∑ T ∈ hfin.toFinset, w972207 T) -
        algebraMap w131897[X] (RatFunc w131897) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) +
        2 * algebraMap w131897[X] (RatFunc w131897) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [w118208, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : w986635 l C = ∑ T ∈ hfin.toFinset, w972207 T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold w136728 w248530 M p
  rw [hsum, w453403, w043832, hsx]
  have hcard : (v121985 l C : RatFunc w131897) = (hfin.toFinset.card : RatFunc w131897) + 1 := by
    rw [v323729 l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap w131897 (RatFunc w131897) (w972207 T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end w733392.V

namespace w733392.V.w953727

open Polynomial WeierstrassCurve.Affine

noncomputable section

section w420246

variable {w131897 : Type} [Field w131897] [DecidableEq w131897] {L : Type} [Field L] [Algebra w131897 L] [DecidableEq L]

theorem w789125 (l : w131897) {x y : w131897} (h : (w651222 l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + v150566 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [w651222] at e
  linear_combination e

theorem w244998 (l : w131897) {x y : L} (h : ((w651222 l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap w131897 L (v150566 l) * x ^ 2 + algebraMap w131897 L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [w651222] at e
  linear_combination e

theorem w065800 (l : w131897) (S : ((w651222 l).toAffine⁄L).Point) (T : (w651222 l).toAffine.Point)
    (hS0 : S ≠ 0) (w404670 : T ≠ 0) (h1 : S ≠ w910061 l L T) (h2 : S ≠ w910061 l L (-T)) :
    w972207 S - algebraMap w131897 L (w972207 T) ≠ 0 ∧
    w972207 (S + w910061 l L T) + w972207 (S + w910061 l L (-T)) =
      2 * algebraMap w131897 L (w972207 T) +
        2 * algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) +
        4 * algebraMap w131897 L ((f l).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 2 ∧
    w281531 (S + w910061 l L T) + w281531 (S + w910061 l L (-T)) =
      2 * w281531 S * (-(algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) /
          (w972207 S - algebraMap w131897 L (w972207 T)) ^ 2) -
        4 * algebraMap w131897 L ((f l).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 3) := by
  rcases S with _ | ⟨w394176, w597710, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨w124289, w915658, hT⟩
  · exact absurd rfl w404670
  obtain ⟨hT', hbc⟩ : ∃ h', w910061 l L (.some w124289 w915658 hT) =
      .some (W' := (w651222 l).toAffine⁄L) (algebraMap w131897 L w124289) (algebraMap w131897 L w915658) h' := ⟨_, rfl⟩
  have hx : w394176 ≠ algebraMap w131897 L w124289 := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : w394176 - algebraMap w131897 L w124289 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', w464422⟩ : ∃ h', w910061 l L (-(.some w124289 w915658 hT)) =
      .some (W' := (w651222 l).toAffine⁄L) (algebraMap w131897 L w124289)
        (algebraMap w131897 L ((w651222 l).toAffine.negY w124289 w915658)) h' := ⟨_, rfl⟩
  rw [hbc, w464422, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have w459056 := w244998 l hS
  have eT := congrArg (algebraMap w131897 L) (w789125 l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap w131897 L ((w651222 l).toAffine.negY w124289 w915658) = -algebraMap w131897 L w915658 := by simp [w651222]
  simp only [w972207, w281531, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, w466378, w690934]
  simp only [w651222, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap w131897 L (v150566 l) = -(1 + algebraMap w131897 L l) := by simp [v150566]
  rw [hA] at w459056 eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * w459056 + 2 * eT
  · field_simp
    linear_combination (-2 * w597710) * w459056 + (-6 * w597710) * eT

end w420246

end

end w733392.V.w953727

namespace w733392.V.w953727

open Polynomial WeierstrassCurve.Affine

noncomputable section

section w043370

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]

theorem w993064 {L : Type} [Field L] (φ : w131897 →+* L) (a : L) :
    w557519 φ a (RatFunc.X : RatFunc w131897) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem w048380 {L : Type} [Field L] (φ : w131897 →+* L) (a : L) (c d e : w131897) (h : a - φ c ≠ 0) :
    w557519 φ a
      (algebraMap w131897 (RatFunc w131897) d / (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) +
        2 * algebraMap w131897 (RatFunc w131897) e / (RatFunc.X - algebraMap w131897 (RatFunc w131897) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := w257257 c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap w131897[X] (RatFunc w131897) (X - Polynomial.C c) =
        RatFunc.X - algebraMap w131897 (RatFunc w131897) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : w131897, algebraMap w131897[X] (RatFunc w131897) (Polynomial.C t) = algebraMap w131897 (RatFunc w131897) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem w936675 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (T : (w651222 l).toAffine.Point) : T ∈ (w713356 l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [w571884]

theorem w329119 {M : Type*} [AddCommMonoid M] (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (g : (w651222 l).toAffine.Point → M) :
    ∑ T ∈ (w713356 l C).toFinset, g (-T) = ∑ T ∈ (w713356 l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [w936675] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [w936675] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem w207395 (l : w131897) (T : (w651222 l).toAffine.Point) : w972207 (-T) = w972207 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem w113649 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) :
    (C : Set (w651222 l).toAffine.Point) = insert 0 (w571884 l C) := by
  rw [w571884, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem w366618 {M : Type*} [AddCommMonoid M] (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (g : (w651222 l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (w713356 l C).toFinset, g T := by
  rw [w113649, finsum_mem_insert _ (by simp [w571884]) (w713356 l C),
    finsum_mem_eq_finite_toFinset_sum _ (w713356 l C)]

theorem w581851 {M : Type*} [AddCommMonoid M] (l : w131897)
    (C : AddSubgroup (w651222 l).toAffine.Point) (U : (w651222 l).toAffine.Point) (hU : U ∈ C)
    (g : (w651222 l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero w131897] {L : Type} [Field L] [Algebra w131897 L] [DecidableEq L]

omit [DecidableEq L] in
theorem w346942 (w131897 : Type) [Field w131897] [CharZero w131897] [Algebra w131897 L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap w131897 L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem w459776 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (w713356 l C).toFinset, a - algebraMap w131897 L (w972207 T) ≠ 0) :
    w557519 (algebraMap w131897 L) a (w248530 l C)
      (a + ∑ T ∈ (w713356 l C).toFinset,
        (algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) / (a - algebraMap w131897 L (w972207 T)) +
          2 * algebraMap w131897 L ((f l).eval (w972207 T)) / (a - algebraMap w131897 L (w972207 T)) ^ 2))
      (1 + ∑ T ∈ (w713356 l C).toFinset,
        (-(algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) / (a - algebraMap w131897 L (w972207 T)) ^ 2) -
          4 * algebraMap w131897 L ((f l).eval (w972207 T)) / (a - algebraMap w131897 L (w972207 T)) ^ 3)) := by
  unfold w248530
  rw [finsum_mem_eq_finite_toFinset_sum _ (w713356 l C)]
  exact (w993064 _ a).add (w557519.v078602 _ _ _ _ fun T hT => w048380 _ a _ _ _ (h T hT))

theorem w355885 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (S : ((w651222 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ w910061 l L T) :
    S ≠ 0 ∧ ∀ T ∈ (w713356 l C).toFinset,
      w972207 S - algebraMap w131897 L (w972207 T) ≠ 0 ∧
      w972207 (S + w910061 l L T) + w972207 (S + w910061 l L (-T)) =
        2 * algebraMap w131897 L (w972207 T) +
          2 * algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) +
          4 * algebraMap w131897 L ((f l).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 2 ∧
      w281531 (S + w910061 l L T) + w281531 (S + w910061 l L (-T)) =
        2 * w281531 S * (-(algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) /
            (w972207 S - algebraMap w131897 L (w972207 T)) ^ 2) -
          4 * algebraMap w131897 L ((f l).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [w936675] at hT
  exact w065800 l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end w043370

end

end w733392.V.w953727

namespace w733392.V

open Polynomial WeierstrassCurve.Affine w733392.V.w953727

theorem w074641 : w388370 := by
  intro w131897 _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := w355885 l C S hSC
  have hrep := w459776 l C (w972207 S) (fun T hT => (key T hT).1)
  rw [hrep.v944032.1, finsum_mem_eq_finite_toFinset_sum _ (w713356 l C)]
  congr 1
  have hr := w329119 l C (fun T => w972207 (S + w910061 l L T) - algebraMap w131897 L (w972207 T))
  simp only [w207395] at hr
  have h2 : (2 : L) * ∑ T ∈ (w713356 l C).toFinset,
        (w972207 (S + w910061 l L T) - algebraMap w131897 L (w972207 T)) =
      2 * ∑ T ∈ (w713356 l C).toFinset,
        (algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) +
          2 * algebraMap w131897 L ((f l).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (w346942 w131897) h2).symm

theorem w191548 : w516528 := by
  intro w131897 _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := w355885 l C S hSC
  have hrep := w459776 l C (w972207 S) (fun T hT => (key T hT).1)
  rw [hrep.v944032.2, w366618 l C (fun T => w281531 (S + w910061 l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := w329119 l C (fun T => w281531 (S + w910061 l L T))
  have h2 : (2 : L) * ∑ T ∈ (w713356 l C).toFinset, w281531 (S + w910061 l L T) =
      2 * (w281531 S * ∑ T ∈ (w713356 l C).toFinset,
        (-(algebraMap w131897 L ((derivative (f l)).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 2) -
          4 * algebraMap w131897 L ((f l).eval (w972207 T)) / (w972207 S - algebraMap w131897 L (w972207 T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (w346942 w131897) h2).symm

end w733392.V

namespace w733392.V.w953727

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897] {L : Type} [Field L] [Algebra w131897 L]
  [DecidableEq L]

theorem w351752 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point)
    (S : ((w651222 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ w910061 l L T) (U : (w651222 l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + w910061 l L U ≠ w910061 l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem w497583 (l : w131897) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (S : ((w651222 l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ w910061 l L T) :
    RatFunc.eval (algebraMap w131897 L) (w972207 S) (w248530 l C) =
      ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), w972207 (S + w910061 l L T) -
        ∑ T ∈ (w713356 l C).toFinset, algebraMap w131897 L (w972207 T) := by
  rw [w733392.V.w074641 w131897 l h0 h1 C L S hSC, w366618 l C (fun T => w972207 (S + w910061 l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (w713356 l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end w733392.V.w953727

namespace w733392.V

open Polynomial WeierstrassCurve.Affine w733392.V.w953727

theorem w047523 : w130534 := by
  intro w131897 _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have w544956 := w351752 l C S hSC U hU
  have w592256 : ∀ {M : Type} [AddCommMonoid M] (g : ((w651222 l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g (S + w910061 l L U + w910061 l L T) =
        ∑ᶠ T ∈ (C : Set (w651222 l).toAffine.Point), g (S + w910061 l L T) := by
    intro M _ g
    have := w581851 l C U hU (fun T => g (S + w910061 l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [w497583 l h0 h1 C _ w544956, w497583 l h0 h1 C _ hSC,
      w592256 (fun P => w972207 P)]
  · rw [w191548 w131897 l h0 h1 C L _ w544956, w191548 w131897 l h0 h1 C L _ hSC, w592256 (fun P => w281531 P)]

end w733392.V
