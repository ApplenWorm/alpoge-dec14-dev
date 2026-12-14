import Mathlib
import P.M56058
import P.M91288
import P.M49594
import P.M22680
import P.M10295
import P.M23559

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w909908

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w696424 {w131897 : Type} [Field w131897] [DecidableEq w131897] {M : Type} [AddCommMonoid M]
    (l : w131897) (T : (w651222 l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (w651222 l).toAffine.Point → M) :
    ∑ᶠ S ∈ w571884 l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem w094015 {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem w749016 {R : Type} [CommRing R] (l u : R) :
    (derivative (w971688 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [w971688, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem w593584 {R : Type} [CommRing R] (l u : R) : (w971688 l).eval u = u * (u - 1) * (u - l) := by
  simp [w971688]

section w023392

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 w223984 : L} {hx : x1 ∈ O} {hy : w223984 ∈ O}

theorem w420332 {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : w617383 O x1 w223984 hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : w617383 O x1 w223984 hx hy)) (hu3 : IsUnit (3 : w617383 O x1 w223984 hx hy))
    (w506213 : IsUnit (N : w617383 O x1 w223984 hx hy))
    (hul : IsUnit (w053395 O x1 w223984 hx hy)) (w781481 : IsUnit (w053395 O x1 w223984 hx hy - 1))
    (x y : E) (h : (w651222 (α (w053395 O x1 w223984 hx hy))).toAffine.Nonsingular x y)
    (w472461 : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → w972207 (i • Point.some x y h) = α (w265440 O x1 w223984 hx hy i).1)
    (i : Fin 5) :
    α (w380183 O x1 w223984 hx hy N i) =
      w219778 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have w955860 : v121985 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [v121985, Nat.card_zmultiples, w472461]
  have hsx : w986635 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (w265440 O x1 w223984 hx hy j).1 := by
    rw [w986635, w696424 _ _ N w472461 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have w038255 : v379739 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (w265440 O x1 w223984 hx hy j).1 ^ 2 -
      2 * (1 + α (w053395 O x1 w223984 hx hy)) * α (w265440 O x1 w223984 hx hy j).1 + α (w053395 O x1 w223984 hx hy)) := by
    rw [v379739, w696424 _ _ N w472461 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, w733392.V.w953727.w690934]
  have w342257 : v405800 (α (w053395 O x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (w265440 O x1 w223984 hx hy j).1 *
      (α (w265440 O x1 w223984 hx hy j).1 - 1) * (α (w265440 O x1 w223984 hx hy j).1 - α (w053395 O x1 w223984 hx hy))) +
      α (w265440 O x1 w223984 hx hy j).1 * (3 * α (w265440 O x1 w223984 hx hy j).1 ^ 2 -
      2 * (1 + α (w053395 O x1 w223984 hx hy)) * α (w265440 O x1 w223984 hx hy j).1 + α (w053395 O x1 w223984 hx hy))) := by
    rw [v405800, w696424 _ _ N w472461 hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, w733392.V.w953727.w690934, w733392.V.w953727.w466378]
  have w353514 : IsUnit (27 : w617383 O x1 w223984 hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have w004267 : IsUnit (9 * (N : w617383 O x1 w223984 hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (w506213.pow 2)
    rwa [show (3 : w617383 O x1 w223984 hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have w694113 : α 3 = 3 := map_ofNat α 3
  have w033666 : α 4 = 4 := map_ofNat α 4
  have w574061 : α 5 = 5 := map_ofNat α 5
  have w586233 : α 7 = 7 := map_ofNat α 7
  have w089285 : α 9 = 9 := map_ofNat α 9
  have w013030 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : w617383 O x1 w223984 hx hy) ^ 3) := hu2.mul (w506213.pow 3)
  have hll : IsUnit (2 * w053395 O x1 w223984 hx hy * (w053395 O x1 w223984 hx hy - 1)) := (hu2.mul hul).mul w781481
  fin_cases i <;>
    simp [w380183, w219778, P, p, Q, R, a, v150566, hsx, w038255, w342257, w955860, w095404, w749016, w593584,
      w094015 α hu3, w094015 α w506213, w094015 α w353514, w094015 α w004267, w094015 α h2n,
      w094015 α hll, div_eq_mul_inv, e2, w694113, w033666, w574061, w586233, w089285, w013030]

end w023392


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev w309906 : ValuationSubring F := (w.valuation F).valuationSubring

theorem w498733 (x : F) : Core.w034681 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.w034681, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem w573068 (x : F) : Core.w034681 w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.w034681, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem w119494 (x : F) : Core.w034681 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.w034681, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem w025038 (x : F) : (w309906 w).valuation x = 1 ↔ Core.w034681 w x = 1 := by
  rw [w498733, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem w476428 (u : w309906 w) (h : Core.w034681 w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((w025038 w _).2 h)

theorem w705502 {a b : F} (h : Core.w034681 w (a * b) = 1) (ha : Core.w034681 w a ≤ 1)
    (hb : Core.w034681 w b ≤ 1) : Core.w034681 w a = 1 := by
  simp only [Core.w034681, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def w510416 (i : ℕ) : Ideal (w309906 w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : w309906 w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem w577502 {a : w309906 w} (ha : a ∈ IsLocalRing.maximalIdeal (w309906 w)) : a ∈ w510416 w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem w133932 {i : ℕ} (hi : 1 ≤ i) {a b : w309906 w} (ha : a ∈ w510416 w i) (hb : b ∈ w510416 w i) :
    a * b ∈ w510416 w (i + 1) := by
  show w.valuation F ((a * b : w309906 w) : F) ≤ _
  rw [show ((a * b : w309906 w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem w358076 (t : w309906 w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ w510416 w n, a ∈ Ideal.span {t ^ k} := by
  have w573381 : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log w573381, ← WithZero.exp_nsmul, WithZero.exp_log w573381,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have w256465 : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ w309906 w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using w256465))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : w309906 w) : F) = a
  rw [show ((t ^ k : w309906 w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 w223984 : L} {hx : x1 ∈ O} {hy : w223984 ∈ O}

theorem w218338 (p : MvPolynomial (Fin 2) O) :
    w804643 O x1 w223984 hx hy (algebraMap _ _ p) = w801414 O x1 w223984 hx hy p :=
  IsLocalization.lift_eq _ _

theorem w600286 (c : O) : algebraMap O (w617383 O x1 w223984 hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) (MvPolynomial.C c) := rfl

theorem w698192 (c : O) : w804643 O x1 w223984 hx hy (algebraMap O _ c) = c := by
  rw [w600286, w218338]; simp [w801414]

theorem w212565 (b : w617383 O x1 w223984 hx hy) (hb : IsUnit (w804643 O x1 w223984 hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (w485854 O x1 w223984 hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (w617383 O x1 w223984 hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (w485854 O x1 w223984 hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (w801414 O x1 w223984 hx hy p) := by
      rw [← w218338, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (w617383 O x1 w223984 hx hy) (⟨p, hp⟩ : (w485854 O x1 w223984 hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem w113562 (Q : w617383 O x1 w223984 hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (v395442 O x1 w223984 hx hy)) (hY : Q (w989778 O x1 w223984 hx hy))
    (w081924 : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (w157548 : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : w617383 O x1 w223984 hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (w617383 O x1 w223984 hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← w600286]; exact hC c
    | add p q hp hq => rw [map_add]; exact w081924 _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (w485854 O x1 w223984 hx hy).primeCompl b
  exact w157548 b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem w209637 {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem v791119 {S : Type} [CommRing S] (w674276 w780643 : w617383 O x1 w223984 hx hy →+* S) (J J' : Ideal S)
    (w303204 : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, w674276 b - w780643 b ∈ J)
    (hO : ∀ c : O, w674276 (algebraMap O _ c) = w780643 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy))
    (w064533 : w754644 (O := O) d1) (w615209 : w754644 (O := O) d2)
    (h1x : d1 (v395442 O x1 w223984 hx hy) = 2 * w989778 O x1 w223984 hx hy)
    (w443835 : d1 (w989778 O x1 w223984 hx hy) = w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy))
    (w951793 : d2 (v395442 O x1 w223984 hx hy) = 0) (w869344 : d2 (w989778 O x1 w223984 hx hy) = 1)
    (hy2 : IsUnit (2 * w989778 O x1 w223984 hx hy)) (l hh : w617383 O x1 w223984 hx hy) (hl : w674276 l = w780643 l)
    (h1l : d1 l = 0) (w126279 : IsUnit (d2 l)) (w502788 : w674276 hh = w780643 hh) (w148600 : IsUnit (d1 hh)) :
    ∀ b, w674276 b - w780643 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = w780643 (Ring.inverse (2 * w989778 O x1 w223984 hx hy)) *
      (w674276 (v395442 O x1 w223984 hx hy) - w780643 (v395442 O x1 w223984 hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, w573381⟩ : ∃ v, v = (w674276 (w989778 O x1 w223984 hx hy) - w780643 (w989778 O x1 w223984 hx hy)) -
      w780643 (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, w674276 b - w780643 b - w780643 (d1 b) * u - w780643 (d2 b) * v ∈ J' := by
    refine w113562 _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, w064533 c, w615209 c]; simp
    · have h2 : w780643 (2 * w989778 O x1 w223984 hx hy) * w780643 (Ring.inverse (2 * w989778 O x1 w223984 hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : w674276 (v395442 O x1 w223984 hx hy) - w780643 (v395442 O x1 w223984 hx hy) - w780643 (d1 (v395442 O x1 w223984 hx hy)) * u -
          w780643 (d2 (v395442 O x1 w223984 hx hy)) * v = 0 := by
        rw [h1x, w951793, map_zero, hu]
        linear_combination (-(w674276 (v395442 O x1 w223984 hx hy) - w780643 (v395442 O x1 w223984 hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : w674276 (w989778 O x1 w223984 hx hy) - w780643 (w989778 O x1 w223984 hx hy) - w780643 (d1 (w989778 O x1 w223984 hx hy)) * u -
          w780643 (d2 (w989778 O x1 w223984 hx hy)) * v = 0 := by
        rw [w443835, w869344, map_one, w573381]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : w674276 (a + b) - w780643 (a + b) - w780643 (d1 (a + b)) * u - w780643 (d2 (a + b)) * v =
          (w674276 a - w780643 a - w780643 (d1 a) * u - w780643 (d2 a) * v) +
            (w674276 b - w780643 b - w780643 (d1 b) * u - w780643 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : w674276 (a * b) - w780643 (a * b) - w780643 (d1 (a * b)) * u - w780643 (d2 (a * b)) * v =
          w780643 a * (w674276 b - w780643 b - w780643 (d1 b) * u - w780643 (d2 b) * v) +
            w780643 b * (w674276 a - w780643 a - w780643 (d1 a) * u - w780643 (d2 a) * v) +
            (w674276 a - w780643 a) * (w674276 b - w780643 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (w303204 _ _ (hδ a) (hδ b))
    · intro a s hs w034466 w572939
      have e : w780643 s * (w674276 a - w780643 a - w780643 (d1 a) * u - w780643 (d2 a) * v) =
          (w674276 (a * s) - w780643 (a * s) - w780643 (d1 (a * s)) * u - w780643 (d2 (a * s)) * v) -
            w780643 a * (w674276 s - w780643 s - w780643 (d1 s) * u - w780643 (d2 s) * v) -
            (w674276 a - w780643 a) * (w674276 s - w780643 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map w780643), e]
      exact J'.sub_mem (J'.sub_mem w572939 (J'.mul_mem_left _ w034466)) (w303204 _ _ (hδ a) (hδ s))
  have w087302 : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (w126279.map w780643)).1 h
  have w556180 : u ∈ J' := by
    have h := hE hh
    rw [w502788, sub_self, zero_sub] at h
    have e : w780643 (d1 hh) * u = -(-(w780643 (d1 hh) * u) - w780643 (d2 hh) * v) - w780643 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (w148600.map w780643)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ w087302)
  intro b
  have e : w674276 b - w780643 b = (w674276 b - w780643 b - w780643 (d1 b) * u - w780643 (d2 b) * v) + w780643 (d1 b) * u +
      w780643 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ w556180)) (J'.mul_mem_left _ w087302)

end Ring

section Sums

theorem w382975 {A O : Type} [CommRing A] [CommRing O] (w231127 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : w231127 b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑w231127)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, w733392.G.w295766.w625574, map_zero, zero_mul, zero_mul]]
  simp

theorem w895659 {A O : Type} [CommRing A] [CommRing O] (w231127 : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : w231127 b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑w231127)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, w733392.G.w295766.w625574, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem w995339 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (w445233 : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst w445233; rfl

end Sums

section w217070

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem w437441 {x1 w223984 : F} {hx : x1 ∈ w309906 w} {hy : w223984 ∈ w309906 w} (N k : ℕ) (w578897 : 1 ≤ k)
    (β : w617383 (w309906 w) x1 w223984 hx hy →+* w309906 w)
    (w231127 d1 w738747 : Derivation ℤ (w617383 (w309906 w) x1 w223984 hx hy) (w617383 (w309906 w) x1 w223984 hx hy))
    (w269608 : w309906 w) (w846707 : (w269608 : F) ≠ 0) (htm : w269608 ∈ IsLocalRing.maximalIdeal (w309906 w))
    (w686547 : w269608 = β (w053395 (w309906 w) x1 w223984 hx hy) - w804643 (w309906 w) x1 w223984 hx hy (w053395 (w309906 w) x1 w223984 hx hy))
    (ψ : w617383 (w309906 w) x1 w223984 hx hy →+* w309906 w ⧸ Ideal.span {w269608 ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j] b) * w269608 ^ j * Ring.inverse (j.factorial : w309906 w)))
    (w373694 : ∀ b, β b - w804643 (w309906 w) x1 w223984 hx hy b ∈ IsLocalRing.maximalIdeal (w309906 w))
    (w980118 : ∀ c : w309906 w, β (algebraMap (w309906 w) _ c) = c) (w568497 : β (w147219 (w309906 w) x1 w223984 hx hy N) = 0)
    (w886360 : w754644 (O := w309906 w) w231127) (w785565 : w231127 (w053395 (w309906 w) x1 w223984 hx hy) = 1)
    (w712058 : w231127 (w147219 (w309906 w) x1 w223984 hx hy N) = 0)
    (w649260 : w804643 (w309906 w) x1 w223984 hx hy (w147219 (w309906 w) x1 w223984 hx hy N) = 0)
    (w064533 : w754644 (O := w309906 w) d1) (h1x : d1 (v395442 (w309906 w) x1 w223984 hx hy) = 2 * w989778 (w309906 w) x1 w223984 hx hy)
    (w443835 : d1 (w989778 (w309906 w) x1 w223984 hx hy) = w095404 (w309906 w) x1 w223984 hx hy (v395442 (w309906 w) x1 w223984 hx hy))
    (h1l : d1 (w053395 (w309906 w) x1 w223984 hx hy) = 0) (w148600 : IsUnit (d1 (w147219 (w309906 w) x1 w223984 hx hy N)))
    (w912881 : w754644 (O := w309906 w) w738747) (w572581 : w738747 (v395442 (w309906 w) x1 w223984 hx hy) = 0)
    (w254979 : w738747 (w989778 (w309906 w) x1 w223984 hx hy) = 1) (w126279 : IsUnit (w738747 (w053395 (w309906 w) x1 w223984 hx hy)))
    (hy2 : IsUnit (2 * w989778 (w309906 w) x1 w223984 hx hy)) (b : w617383 (w309906 w) x1 w223984 hx hy) :
    β b - ∑ j ∈ Finset.range k, w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j] b) * w269608 ^ j *
      Ring.inverse (j.factorial : w309906 w) ∈ Ideal.span {w269608 ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})).comp β b - ψ b ∈ (w510416 w 1).map (Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply w577502
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j + 1] b) * w269608 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : w309906 w) ∈ IsLocalRing.maximalIdeal (w309906 w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j + 1] b) * w269608 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : w309906 w) + w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[0] b) * w269608 ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : w309906 w)) = (β b - w804643 (w309906 w) x1 w223984 hx hy b) -
        ∑ j ∈ Finset.range k', w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j + 1] b) * w269608 ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : w309906 w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (w373694 b) hs
  have w264725 : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})).comp β b - ψ b ∈
      (w510416 w i).map (Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine v791119 ((Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 w738747 w064533 w912881 h1x w443835 w572581 w254979
        hy2 (w053395 (w309906 w) x1 w223984 hx hy) (w147219 (w309906 w) x1 w223984 hx hy N) ?_ h1l w126279 ?_ w148600
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (w133932 w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, w980118, hψ, w382975 _ _ _ _ _ (w886360 c), w698192]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← w686547]
          exact Ideal.subset_span (by simp)
        · rw [w895659 _ _ _ _ _ w785565, show β (w053395 (w309906 w) x1 w223984 hx hy) - (w804643 (w309906 w) x1 w223984 hx hy (w053395 (w309906 w) x1 w223984 hx hy) + w269608) = 0 by rw [w686547]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, w568497, w382975 _ _ _ _ _ w712058, w649260]
  obtain ⟨n, hn1, hn⟩ := w358076 w w269608 w846707 (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (w264725 n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {w269608 ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end w217070

end

end w733392.L.w909908

namespace w733392.L

open Polynomial WeierstrassCurve.Affine w733392.L.w909908 NumberField IsDedekindDomain

theorem w878763 (w637049 : w633438) (w856353 : w864513) (w379293 : w000853) : v972529 := by
  intro F _ _ _ w N k w702372 x1 w223984 l' w870831 w481983 h h' w443466 w472461 w955860 w134576 w466624 hwk w955185 w493695 w785386
    w982634 hdx hdy w713276
  have hle : ∀ n : ℕ, Core.w034681 w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have w558977 : Core.w034681 w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.w034681 w 2 = 1 := w705502 w w134576 w558977 (hle N)
  have hN1 : Core.w034681 w (N : F) = 1 := w705502 w (by rwa [mul_comm] at w134576) (hle N) w558977
  have w683070 : w713127 (w309906 w) w702372 N := ⟨(w025038 w _).2 w134576, (w025038 w _).2 w466624,
    (w025038 w _).2 w955185, (w025038 w _).2 w493695⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, w308160, hmul⟩ := w637049 F w702372 x1 w223984 h N (w309906 w) w443466 w472461 w683070
  obtain ⟨d1, w064533, h1x, w443835, h1l, -, w649260, -, w148600⟩ :=
    w856353 F w702372 x1 w223984 h N (w309906 w) w443466 w472461 w683070 hx hy
  obtain ⟨⟨w231127, w886360, w785565, w712058⟩, hΦ⟩ := w379293 F w702372 x1 w223984 h N (w309906 w) w443466 w472461 w683070 hx hy
  obtain ⟨-, -, -, -, -, w639332⟩ := hΦ w231127 w886360 w785565 w712058
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j] (w380183 (w309906 w) x1 w223984 hx hy N i)) : w309906 w) : F) =
        MvPolynomial.aeval (w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (w639332 i)
    simp only [w733392.G.w015023, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have w252118 : w870831 - x1 ∈ w309906 w := le_of_lt ((w573068 w _).1 hdx)
  have w208548 : w481983 - w223984 ∈ w309906 w := le_of_lt ((w573068 w _).1 hdy)
  have hx' : w870831 ∈ w309906 w := by simpa using (w309906 w).add_mem _ _ hx w252118
  have hy' : w481983 ∈ w309906 w := by simpa using (w309906 w).add_mem _ _ hy w208548
  have w978027 : (⟨w870831, hx'⟩ : w309906 w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (w309906 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((w573068 w _).1 hdx)
  have w508645 : (⟨w481983, hy'⟩ : w309906 w) - ⟨w223984, hy⟩ ∈ IsLocalRing.maximalIdeal (w309906 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((w573068 w _).1 hdy)
  have hres : (IsLocalRing.residue (w309906 w)).comp (w801414 (w309906 w) w870831 w481983 hx' hy') =
      (IsLocalRing.residue (w309906 w)).comp (w801414 (w309906 w) x1 w223984 hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [w801414]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, w801414, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 w978027
    · simp only [RingHom.comp_apply, w801414, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 w508645
  obtain ⟨β, hβ⟩ : ∃ β : w617383 (w309906 w) x1 w223984 hx hy →+* w309906 w,
      ∀ p, β (algebraMap _ _ p) = w801414 (w309906 w) w870831 w481983 hx' hy' p :=
    ⟨IsLocalization.lift (M := (w485854 (w309906 w) x1 w223984 hx hy).primeCompl)
      (g := w801414 (w309906 w) w870831 w481983 hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have w980118 : ∀ c : w309906 w, β (algebraMap (w309906 w) _ c) = c := fun c => by
    rw [w600286, hβ]; simp [w801414]
  have w655147 : β (v395442 (w309906 w) x1 w223984 hx hy) = ⟨w870831, hx'⟩ := by rw [v395442, hβ]; simp [w801414]
  have w185832 : β (w989778 (w309906 w) x1 w223984 hx hy) = ⟨w481983, hy'⟩ := by rw [w989778, hβ]; simp [w801414]
  have w373694 : ∀ b, β b - w804643 (w309906 w) x1 w223984 hx hy b ∈ IsLocalRing.maximalIdeal (w309906 w) := by
    have e : (IsLocalRing.residue (w309906 w)).comp β =
        (IsLocalRing.residue (w309906 w)).comp (w804643 (w309906 w) x1 w223984 hx hy) := by
      refine IsLocalization.ringHom_ext (w485854 (w309906 w) x1 w223984 hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, w218338]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : w617383 (w309906 w) x1 w223984 hx hy →+* F, α = (algebraMap (w309906 w) F).comp β :=
    ⟨_, rfl⟩
  have w225469 : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (v395442 (w309906 w) x1 w223984 hx hy) = w870831 := by rw [w225469, w655147]
  have w225169 : α (w989778 (w309906 w) x1 w223984 hx hy) = w481983 := by rw [w225469, w185832]
  have hxx' : w870831 * (w870831 - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have w237843 : α (w053395 (w309906 w) x1 w223984 hx hy) = l' := by
    have e : α (w053395 (w309906 w) x1 w223984 hx hy) = w870831 - w481983 ^ 2 * (w870831 * (w870831 - 1))⁻¹ := by
      rw [w053395, map_sub, map_mul, map_pow, w094015 α hxx, map_mul, map_sub, map_one, hαx, w225169]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [w651222, v150566] at heq
    have w574872 : w481983 ^ 2 = w870831 * (w870831 - 1) * (w870831 - l') := by linear_combination heq
    rw [e, w574872, mul_comm (w870831 * (w870831 - 1)) (w870831 - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst w237843
  have w742152 : ∀ i, 0 < i → i < N → ∃ hi : (w651222 (α (w053395 (w309906 w) x1 w223984 hx hy))).toAffine.Nonsingular
      (α (w265440 (w309906 w) x1 w223984 hx hy i).1) (α (w265440 (w309906 w) x1 w223984 hx hy i).2),
      Point.some _ _ hi = i • Point.some w870831 w481983 h' := by
    intro i w802658 w999028
    obtain ⟨h1, hi, e⟩ := hmul F α i w802658 w999028
    exact ⟨hi, by rw [e, w995339 h1 h' hαx w225169]⟩
  have w598021 : ∀ i, 0 < i → i < N →
      w972207 (i • Point.some w870831 w481983 h') = α (w265440 (w309906 w) x1 w223984 hx hy i).1 := by
    intro i w802658 w999028; obtain ⟨hi, e⟩ := w742152 i w802658 w999028; rw [← e]; rfl
  have w163888 : ∀ b : w617383 (w309906 w) x1 w223984 hx hy,
      Core.w034681 w (algebraMap (w309906 w) F (w804643 (w309906 w) x1 w223984 hx hy b)) = 1 → IsUnit b :=
    fun b hb => w212565 b (w476428 w _ hb)
  have hu2 : IsUnit (2 : w617383 (w309906 w) x1 w223984 hx hy) :=
    w163888 _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : w617383 (w309906 w) x1 w223984 hx hy) :=
    w163888 _ (by rw [map_ofNat, map_ofNat]; exact w466624)
  have w506213 : IsUnit (N : w617383 (w309906 w) x1 w223984 hx hy) :=
    w163888 _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (w053395 (w309906 w) x1 w223984 hx hy) :=
    w163888 _ (by rw [ValuationSubring.algebraMap_apply, w308160]; exact w955185)
  have w781481 : IsUnit (w053395 (w309906 w) x1 w223984 hx hy - 1) := w163888 _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, w308160]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) w702372
    show NumberField.HeightOneSpectrum.adicAbv F w (w702372 - 1) = 1
    rw [← e]; exact w493695)
  have w215862 := w420332 α N (by omega) hu2 hu3 w506213 hul w781481 w870831 w481983 h' w955860 w598021
  have w637803 : α (w147219 (w309906 w) x1 w223984 hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := w742152 (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some w870831 w481983 h' = -Point.some w870831 w481983 h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← w955860, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [w147219, map_sub, ex, hαx, sub_self]
  have w568497 : β (w147219 (w309906 w) x1 w223984 hx hy N) = 0 := Subtype.ext (by rw [← w225469, w637803]; rfl)
  obtain ⟨w269608, w686547⟩ : ∃ w269608 : w309906 w, w269608 = β (w053395 (w309906 w) x1 w223984 hx hy) -
      w804643 (w309906 w) x1 w223984 hx hy (w053395 (w309906 w) x1 w223984 hx hy) := ⟨_, rfl⟩
  have htF : (w269608 : F) = α (w053395 (w309906 w) x1 w223984 hx hy) - w702372 := by rw [w686547, ← w308160, w225469]; rfl
  have htm : w269608 ∈ IsLocalRing.maximalIdeal (w309906 w) := w686547 ▸ w373694 _
  have w846707 : (w269608 : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 w713276
  have hk : IsUnit (k.factorial : w309906 w) := w476428 w _ (by
    rw [show ((k.factorial : w309906 w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (w309906 w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := w733392.G.w426501 (w617383 (w309906 w) x1 w223984 hx hy) (w309906 w) w231127 (w804643 (w309906 w) x1 w223984 hx hy)
    w269608 k hk
  obtain ⟨w738747, hdy, -⟩ := w733392.G.w850572 ℤ (MvPolynomial (Fin 2) (w309906 w)) (w617383 (w309906 w) x1 w223984 hx hy)
    (w485854 (w309906 w) x1 w223984 hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have w572581 : w738747 (v395442 (w309906 w) x1 w223984 hx hy) = 0 := by rw [v395442, hdy]; simp
  have w254979 : w738747 (w989778 (w309906 w) x1 w223984 hx hy) = 1 := by rw [w989778, hdy]; simp
  have w912881 : w754644 (O := w309906 w) w738747 := fun c => by rw [w600286, hdy]; simp
  have w126279 : IsUnit (w738747 (w053395 (w309906 w) x1 w223984 hx hy)) := by
    have hinv : w738747 (Ring.inverse (v395442 (w309906 w) x1 w223984 hx hy * (v395442 (w309906 w) x1 w223984 hx hy - 1))) = 0 :=
      w209637 w738747 hxx (by
        rw [Derivation.leibniz, map_sub, w572581, Derivation.map_one_eq_zero]; simp)
    have e : w738747 (w053395 (w309906 w) x1 w223984 hx hy) = -(2 * w989778 (w309906 w) x1 w223984 hx hy *
        Ring.inverse (v395442 (w309906 w) x1 w223984 hx hy * (v395442 (w309906 w) x1 w223984 hx hy - 1))) := by
      rw [w053395, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, w572581, w254979]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, w804643 (w309906 w) x1 w223984 hx hy ((⇑w231127)^[j] b) * w269608 ^ j *
      Ring.inverse (j.factorial : w309906 w) ∈ Ideal.span {w269608 ^ k} := by
    rcases Nat.eq_zero_or_pos k with w532320 | w578897
    · subst w532320; intro b; simp
    exact w437441 w N k w578897 β w231127 d1 w738747 w269608 w846707 htm w686547 ψ hψ w373694 w980118 w568497 w886360 w785565 w712058 w649260
      w064533 h1x w443835 h1l (w212565 _ w148600) w912881 w572581 w254979 w126279 hy2
  have w182642 : ∀ i, w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h)) i =
      ((w804643 (w309906 w) x1 w223984 hx hy (w380183 (w309906 w) x1 w223984 hx hy N i) : w309906 w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have w424543 : ∀ i, w219778 (α (w053395 (w309906 w) x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some w870831 w481983 h')) i =
      ((β (w380183 (w309906 w) x1 w223984 hx hy N i) : w309906 w) : F) := fun i => by rw [← w215862, w225469]
  have w190203 : w219778 (α (w053395 (w309906 w) x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some w870831 w481983 h')) 0 -
      w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h)) 0 = (w269608 : F) := by
    rw [htF]; simp [w219778]
  unfold Core.v621234
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [w182642]; exact (w804643 (w309906 w) x1 w223984 hx hy _).2
  · rw [w424543]; exact (β _).2
  · rw [w190203]
    exact (w573068 w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [w190203]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (w380183 (w309906 w) x1 w223984 hx hy N i))
    have w383438 : algebraMap (w309906 w) F (∑ j ∈ Finset.range k, w804643 (w309906 w) x1 w223984 hx hy
        ((⇑w231127)^[j] (w380183 (w309906 w) x1 w223984 hx hy N i)) * w269608 ^ j * Ring.inverse (j.factorial : w309906 w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (w269608 : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        w094015 _ (w733392.G.w295766.w174026 hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : w219778 (α (w053395 (w309906 w) x1 w223984 hx hy)) (AddSubgroup.zmultiples (Point.some w870831 w481983 h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (w219778 w702372 (AddSubgroup.zmultiples (Point.some x1 w223984 h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (w269608 : F) ^ j / (j.factorial : F) =
        (c : F) * (w269608 : F) ^ k := by
      rw [w424543, ← w383438]
      have := congrArg (algebraMap (w309906 w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.w034681, map_mul, map_pow]
    have w578897 : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (w119494 w _).2 c.2
    rw [w578897, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem w465531 : w733392.L.v972529 := w878763 w589714 w030136 w564601

end w733392.L
