import Mathlib
import P.M56058
import P.M13907
import P.M22680
import P.M53064

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w337289

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w124976 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem w995339 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem w570278 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem w211595 {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section w538504

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 w223984 : L) (hx : x1 ∈ O) (hy : w223984 ∈ O)

def w452268 : w617383 O x1 w223984 hx hy →+* L := (algebraMap O L).comp (w804643 O x1 w223984 hx hy)

theorem w218338 (p : MvPolynomial (Fin 2) O) :
    w804643 O x1 w223984 hx hy (algebraMap _ (w617383 O x1 w223984 hx hy) p) = w801414 O x1 w223984 hx hy p := by
  unfold w804643; exact IsLocalization.lift_eq _ _

theorem w287434 : w452268 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) = x1 := by
  simp [w452268, v395442, w218338, w801414]

theorem w718815 : w452268 O x1 w223984 hx hy (w989778 O x1 w223984 hx hy) = w223984 := by
  simp [w452268, w989778, w218338, w801414]

theorem w212565 (a : w617383 O x1 w223984 hx hy) (h : IsUnit (w804643 O x1 w223984 hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (w485854 O x1 w223984 hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (w617383 O x1 w223984 hx hy) p s
  have hs : IsUnit (w801414 O x1 w223984 hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (w801414 O x1 w223984 hx hy p) := by
    have := congrArg (w804643 O x1 w223984 hx hy) hspec
    rw [map_mul, w218338, w218338] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (w485854 O x1 w223984 hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (w617383 O x1 w223984 hx hy) (w485854 O x1 w223984 hx hy) p s).2 hpc

theorem w142379 (a : w617383 O x1 w223984 hx hy) (h : O.valuation (w452268 O x1 w223984 hx hy a) = 1) : IsUnit a :=
  w212565 O x1 w223984 hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem w412199 (hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1))) :
    w989778 O x1 w223984 hx hy ^ 2 = v395442 O x1 w223984 hx hy ^ 3 - (1 + w053395 O x1 w223984 hx hy) * v395442 O x1 w223984 hx hy ^ 2 +
      w053395 O x1 w223984 hx hy * v395442 O x1 w223984 hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold w053395
  linear_combination (-(w989778 O x1 w223984 hx hy ^ 2)) * h

theorem w814781 (u : w617383 O x1 w223984 hx hy) :
    w095404 O x1 w223984 hx hy u = 3 * u ^ 2 - 2 * (1 + w053395 O x1 w223984 hx hy) * u + w053395 O x1 w223984 hx hy := by
  simp [w095404, w971688]; ring

theorem w532255 {E : Type} [Field E] (α : w617383 O x1 w223984 hx hy →+* E) (l' : E)
    (hl : α (w053395 O x1 w223984 hx hy) = l') (w869344 : IsUnit (2 * w989778 O x1 w223984 hx hy))
    (hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1))) :
    (w651222 l').toAffine.Nonsingular (α (v395442 O x1 w223984 hx hy)) (α (w989778 O x1 w223984 hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (w412199 O x1 w223984 hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [w651222, v150566]
    linear_combination this
  · have := (w869344.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [w651222] using this

theorem w303251 {E : Type} [Field E] [DecidableEq E] (α : w617383 O x1 w223984 hx hy →+* E) (l' : E)
    (hl : α (w053395 O x1 w223984 hx hy) = l') (w869344 : IsUnit (2 * w989778 O x1 w223984 hx hy))
    (h1 : (w651222 l').toAffine.Nonsingular (α (v395442 O x1 w223984 hx hy)) (α (w989778 O x1 w223984 hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((w265440 O x1 w223984 hx hy j).1 - v395442 O x1 w223984 hx hy)) →
      ∃ hi : (w651222 l').toAffine.Nonsingular (α (w265440 O x1 w223984 hx hy (n + 2)).1)
          (α (w265440 O x1 w223984 hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (w989778 O x1 w223984 hx hy) ≠ (w651222 l').toAffine.negY (α (v395442 O x1 w223984 hx hy)) (α (w989778 O x1 w223984 hx hy)) := by
    have h0 := (w869344.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, w651222]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (w651222 l').toAffine.Nonsingular (α (w265440 O x1 w223984 hx hy 2).1) (α (w265440 O x1 w223984 hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have w721173 := slope_of_Y_ne (W := (w651222 l').toAffine) rfl hay
    apply w570278
    · show α ((w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX (v395442 O x1 w223984 hx hy) (v395442 O x1 w223984 hx hy)
        (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy))) = _
      rw [w721173, w814781]
      simp only [addX, negY, w849133, w651222, v150566, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, w124976 α _ w869344, hl]
      ring
    · show α ((w849133 (w053395 O x1 w223984 hx hy)).toAffine.addY (v395442 O x1 w223984 hx hy) (v395442 O x1 w223984 hx hy)
        (w989778 O x1 w223984 hx hy)
        (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy))) = _
      rw [w721173, w814781]
      simp only [addY, negAddY, addX, negY, w849133, w651222, v150566, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, w124976 α _ w869344, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (w651222 l').toAffine.Nonsingular (α (w265440 O x1 w223984 hx hy (n + 3)).1)
        (α (w265440 O x1 w223984 hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have w713276 : α (w265440 O x1 w223984 hx hy (n + 2)).1 ≠ α (v395442 O x1 w223984 hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne w713276]
    have w721173 := slope_of_X_ne (W := (w651222 l').toAffine) (y₁ := α (w265440 O x1 w223984 hx hy (n + 2)).2)
      (y₂ := α (w989778 O x1 w223984 hx hy)) w713276
    apply w570278
    · show α ((w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX (w265440 O x1 w223984 hx hy (n + 2)).1 (v395442 O x1 w223984 hx hy)
        (((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
          Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy))) = _
      rw [w721173]
      simp only [addX, w849133, w651222, v150566, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, w124976 α _ hu2, hl]
      ring
    · show α ((w849133 (w053395 O x1 w223984 hx hy)).toAffine.addY (w265440 O x1 w223984 hx hy (n + 2)).1 (v395442 O x1 w223984 hx hy)
        (w265440 O x1 w223984 hx hy (n + 2)).2
        (((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
          Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy))) = _
      rw [w721173]
      simp only [addY, negAddY, addX, negY, w849133, w651222, v150566, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, w124976 α _ hu2, hl]
      ring

end w538504

end

end w733392.L.w337289

namespace w733392.L.w337289

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem w729887 (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem v537076 (O : ValuationSubring L) (N : ℕ) (w733453 : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  w211595 O 2 N (by exact_mod_cast w729887 O 2) (w729887 O N) w733453

theorem w120567 {l a : L} (h : (w651222 l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact w995339 rfl (by simp [negY, w651222])

variable [DecidableEq L]

theorem w831257 {l a : L} (h : (w651222 l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← w120567 h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem w510846 (hint : w733392.C.w758603) (w702372 x1 w223984 : L) (h : (w651222 w702372).toAffine.Nonsingular x1 w223984) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (w472461 : addOrderOf (Point.some x1 w223984 h) = N)
    (hU : w713127 O w702372 N) : x1 ∈ O ∧ w223984 ∈ O := by
  obtain ⟨w733453, -, w013595, w135753⟩ := hU
  have w003307 : N • Point.some x1 w223984 h = 0 := w472461 ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 w223984 h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O w702372 N (by omega) w733453 w013595 w135753 _ w003307 hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff w223984).1 h2⟩

theorem w109038 (w003997 : w733392.C.w988018) (hdiff : w733392.C.w722323) (w702372 x1 w223984 : L)
    (h : (w651222 w702372).toAffine.Nonsingular x1 w223984) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (w472461 : addOrderOf (Point.some x1 w223984 h) = N) (hU : w713127 O w702372 N) (hx : x1 ∈ O) (hy : w223984 ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation w223984 = 1 ∧
      IsUnit (2 * w989778 O x1 w223984 hx hy) ∧ IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)) ∧
      w452268 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy) = w702372 ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((w265440 O x1 w223984 hx hy i).1 - v395442 O x1 w223984 hx hy) := by
  obtain ⟨P, w799076⟩ : ∃ P, P = Point.some x1 w223984 h := ⟨_, rfl⟩
  rw [← w799076] at w472461
  obtain ⟨w733453, -, w013595, w135753⟩ := hU
  have w308160 : w702372 ≠ 0 := by rintro rfl; simp at w013595
  have w239942 : w702372 ≠ 1 := by rintro rfl; simp at w135753
  have w128625 : 0 < N := by omega
  have w003307 : N • P = 0 := w472461 ▸ addOrderOf_nsmul_eq_zero _
  have w387345 : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (w472461 ▸ hi)
  have hP0 : P ≠ 0 := by simpa using w387345 1 one_pos (by omega)
  obtain ⟨w291978, -⟩ := v537076 O N w733453
  have hyv : O.valuation w223984 = 1 := by
    have := w003997 L O w702372 N w128625 w733453 w013595 w135753 P w003307 hP0 (w387345 2 (by norm_num) (by omega))
    rw [w799076] at this; exact this
  have w222352 : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, w291978, w733453, one_mul]
  have w740659 : ∀ (a : L) (ha : (w651222 w702372).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := w831257 ha N
    have w146387 : 2 • Point.some a 0 ha = 0 := by simpa using w831257 ha 1
    have w713276 : P ≠ Point.some a 0 ha := fun he => w387345 2 (by norm_num) (by omega) (by rw [he]; exact w146387)
    have hne' : P ≠ -Point.some a 0 ha := by rw [w120567]; exact w713276
    have w307765 : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have w590194 : (2 * N) • P = 0 := by rw [mul_nsmul', w003307, smul_zero]
    have := hdiff L O w702372 (2 * N) (by omega) w222352 w013595 w135753 _ _ w590194 hQ hP0 w307765 w713276 hne'
    rw [w799076] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using w740659 0 (w645305 w308160)
  have he1 : (w651222 w702372).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [w651222, v150566]; ring, Or.inl ?_⟩
    simp only [w651222, v150566]
    intro hc; apply w239942; linear_combination hc
  have w858467 : O.valuation (x1 - 1) = 1 := w740659 1 he1
  have w869344 : IsUnit (2 * w989778 O x1 w223984 hx hy) := w142379 O x1 w223984 hx hy _
    (by rw [map_mul, map_ofNat, w718815, map_mul, w291978, hyv, one_mul])
  have hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)) := w142379 O x1 w223984 hx hy _
    (by rw [map_mul, map_sub, map_one, w287434, map_mul, hvx, w858467, one_mul])
  have hl : w452268 O x1 w223984 hx hy (w053395 O x1 w223984 hx hy) = w702372 := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have w709511 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at w858467; exact zero_ne_one w858467
    have he : w223984 ^ 2 = x1 ^ 3 - (1 + w702372) * x1 ^ 2 + w702372 * x1 := by
      have := (equation_iff x1 w223984).1 h.1
      simp only [w651222, v150566] at this; linear_combination this
    unfold w053395
    rw [map_sub, map_mul, map_pow, w124976 _ _ hw, map_mul, map_sub, map_one, w287434, w718815, he]
    field_simp
    ring
  have w860464 := w532255 O x1 w223984 hx hy (w452268 O x1 w223984 hx hy) w702372 hl w869344 hw
  have w717890 : Point.some _ _ w860464 = P := by rw [w799076]; exact w995339 (w287434 ..) (w718815 ..)
  refine ⟨hvx, w858467, hyv, w869344, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro w264240 w999028
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := w303251 O x1 w223984 hx hy (w452268 O x1 w223984 hx hy) w702372 hl w869344 w860464 j
      (fun j' hj' w223493 => IH j' (by omega) hj' (by omega))
    rw [w717890] at hPi
    have hS : w972207 ((j + 2) • P) = w452268 O x1 w223984 hx hy (w265440 O x1 w223984 hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have w790653 : N • ((j + 2) • P) = 0 := by rw [smul_comm, w003307, smul_zero]
    have hS0 := w387345 (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => w387345 (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have w048503 : (j + 2) • P ≠ -P := fun he => w387345 (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have w573381 := hdiff L O w702372 N w128625 w733453 w013595 w135753 _ _ w790653 w003307 hS0 hP0 hST w048503
    rw [hS, w799076] at w573381
    apply w142379
    rw [map_sub, w287434]; exact w573381

end Main

end

end w733392.L.w337289

namespace w733392.L

open WeierstrassCurve.Affine

theorem w816514 (hint : w733392.C.w758603) (w003997 : w733392.C.w988018) (hdiff : w733392.C.w722323) : w733392.L.w633438 := by
  intro L _ _ _ w702372 x1 w223984 h N O hN w472461 hU
  obtain ⟨hx, hy⟩ := w337289.w510846 hint w702372 x1 w223984 h N O hN w472461 hU
  obtain ⟨hvx, w858467, -, w869344, hw, hl, hu⟩ := w337289.w109038 w003997 hdiff w702372 x1 w223984 h N O hN w472461 hU hx hy
  refine ⟨hx, hy, hvx, w858467, w869344, hu, hw, hl, ?_⟩
  intro E _ _ α i w802658 w999028
  have h1 := w337289.w532255 O x1 w223984 hx hy α _ rfl w869344 hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact w337289.w303251 O x1 w223984 hx hy α _ rfl w869344 h1 j (fun j' hj' w223493 => hu j' hj' (by omega))

end w733392.L

namespace w733392.L.w337289

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 w223984 : L) (hx : x1 ∈ O) (hy : w223984 ∈ O)

theorem w917704 (hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1))) :
    ∃ d : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy), w754644 (O := O) d ∧
      d (v395442 O x1 w223984 hx hy) = 2 * w989778 O x1 w223984 hx hy ∧
      d (w989778 O x1 w223984 hx hy) = w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let w109557 : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := w733392.G.w850572 ℤ (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy)
    (w485854 O x1 w223984 hx hy).primeCompl (w109557.restrictScalars ℤ)
  have hR : ∀ p, (w109557.restrictScalars ℤ) p = w109557 p := fun _ => rfl
  have w966046 : algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) (MvPolynomial.X 0) = v395442 O x1 w223984 hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) (MvPolynomial.X 1) = w989778 O x1 w223984 hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (w485854 O x1 w223984 hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (w617383 O x1 w223984 hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← w966046, hD', hR]
    simp only [w109557, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, w966046, hX1, smul_eq_mul]
    linear_combination (2 * w989778 O x1 w223984 hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [w109557, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, w966046, hX1, smul_eq_mul]
    rw [w814781]
    unfold w053395
    linear_combination (v395442 O x1 w223984 hx hy ^ 2 - v395442 O x1 w223984 hx hy) * h

theorem w753031 (d : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy)) (hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)))
    (hdx : d (v395442 O x1 w223984 hx hy) = 2 * w989778 O x1 w223984 hx hy)
    (hdy : d (w989778 O x1 w223984 hx hy) = w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy)) :
    d (w053395 O x1 w223984 hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have w959680 : d (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)) =
      (2 * v395442 O x1 w223984 hx hy - 1) * (2 * w989778 O x1 w223984 hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := w492822 d _ _ h
  rw [w959680] at hdu
  rw [w814781] at hdy
  unfold w053395 at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * w989778 O x1 w223984 hx hy) * h

theorem w782267 (d : Derivation ℤ (w617383 O x1 w223984 hx hy) (w617383 O x1 w223984 hx hy)) (w869344 : IsUnit (2 * w989778 O x1 w223984 hx hy))
    (hw : IsUnit (v395442 O x1 w223984 hx hy * (v395442 O x1 w223984 hx hy - 1)))
    (hdx : d (v395442 O x1 w223984 hx hy) = 2 * w989778 O x1 w223984 hx hy)
    (hdy : d (w989778 O x1 w223984 hx hy) = 3 * v395442 O x1 w223984 hx hy ^ 2 - 2 * (1 + w053395 O x1 w223984 hx hy) * v395442 O x1 w223984 hx hy +
      w053395 O x1 w223984 hx hy)
    (hdl : d (w053395 O x1 w223984 hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((w265440 O x1 w223984 hx hy j).1 - v395442 O x1 w223984 hx hy)) →
      d (w265440 O x1 w223984 hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : w617383 O x1 w223984 hx hy) * (w265440 O x1 w223984 hx hy (n + 2)).2 ∧
      d (w265440 O x1 w223984 hx hy (n + 2)).2 = ((n + 2 : ℕ) : w617383 O x1 w223984 hx hy) *
        (3 * (w265440 O x1 w223984 hx hy (n + 2)).1 ^ 2 - 2 * (1 + w053395 O x1 w223984 hx hy) * (w265440 O x1 w223984 hx hy (n + 2)).1 +
          w053395 O x1 w223984 hx hy) ∧
      (w265440 O x1 w223984 hx hy (n + 2)).2 ^ 2 = (w265440 O x1 w223984 hx hy (n + 2)).1 ^ 3 -
        (1 + w053395 O x1 w223984 hx hy) * (w265440 O x1 w223984 hx hy (n + 2)).1 ^ 2 +
          w053395 O x1 w223984 hx hy * (w265440 O x1 w223984 hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (w265440 O x1 w223984 hx hy 2).1 =
        (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy)) ^ 2 +
          (1 + w053395 O x1 w223984 hx hy) - v395442 O x1 w223984 hx hy - v395442 O x1 w223984 hx hy := by
      show (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX (v395442 O x1 w223984 hx hy) (v395442 O x1 w223984 hx hy)
        (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy)) = _
      simp only [addX, w849133]; ring
    have hy2 : (w265440 O x1 w223984 hx hy 2).2 =
        -((w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy)) *
          ((w265440 O x1 w223984 hx hy 2).1 - v395442 O x1 w223984 hx hy) + w989778 O x1 w223984 hx hy) := by
      rw [show (w265440 O x1 w223984 hx hy 2).2 = (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addY (v395442 O x1 w223984 hx hy)
          (v395442 O x1 w223984 hx hy) (w989778 O x1 w223984 hx hy)
          (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy)) from rfl,
        show (w265440 O x1 w223984 hx hy 2).1 = (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX (v395442 O x1 w223984 hx hy)
          (v395442 O x1 w223984 hx hy)
          (w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy) * Ring.inverse (2 * w989778 O x1 w223984 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, w849133]; ring
    have key := w997479 d (v395442 O x1 w223984 hx hy) (w989778 O x1 w223984 hx hy) (w053395 O x1 w223984 hx hy)
      (Ring.inverse (2 * w989778 O x1 w223984 hx hy)) _ _ _ (w412199 O x1 w223984 hx hy hw)
      (Ring.mul_inverse_cancel _ w869344) hdx hdy hdl (by rw [w814781]) hx2 hy2
    show d (w265440 O x1 w223984 hx hy 2).1 = 2 * ((2 : ℕ) : w617383 O x1 w223984 hx hy) * (w265440 O x1 w223984 hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (w265440 O x1 w223984 hx hy (n + 3)).1 =
        (((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
          Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy)) ^ 2 +
          (1 + w053395 O x1 w223984 hx hy) - (w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy := by
      show (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX (w265440 O x1 w223984 hx hy (n + 2)).1 (v395442 O x1 w223984 hx hy)
        (((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
          Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy)) = _
      simp only [addX, w849133]; ring
    have w722886 : (w265440 O x1 w223984 hx hy (n + 3)).2 =
        -((((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
          Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy)) *
          ((w265440 O x1 w223984 hx hy (n + 3)).1 - (w265440 O x1 w223984 hx hy (n + 2)).1) + (w265440 O x1 w223984 hx hy (n + 2)).2) := by
      rw [show (w265440 O x1 w223984 hx hy (n + 3)).2 = (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addY
          (w265440 O x1 w223984 hx hy (n + 2)).1 (v395442 O x1 w223984 hx hy) (w265440 O x1 w223984 hx hy (n + 2)).2
          (((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
            Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy)) from rfl,
        show (w265440 O x1 w223984 hx hy (n + 3)).1 = (w849133 (w053395 O x1 w223984 hx hy)).toAffine.addX
          (w265440 O x1 w223984 hx hy (n + 2)).1 (v395442 O x1 w223984 hx hy)
          (((w265440 O x1 w223984 hx hy (n + 2)).2 - w989778 O x1 w223984 hx hy) *
            Ring.inverse ((w265440 O x1 w223984 hx hy (n + 2)).1 - v395442 O x1 w223984 hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, w849133]; ring
    have key := w253132 d (v395442 O x1 w223984 hx hy) (w989778 O x1 w223984 hx hy) (w053395 O x1 w223984 hx hy) _ _ _
      ((n + 2 : ℕ) : w617383 O x1 w223984 hx hy) _ _ _ (w412199 O x1 w223984 hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 w722886
    have hk : ((n + 1 + 2 : ℕ) : w617383 O x1 w223984 hx hy) = ((n + 2 : ℕ) : w617383 O x1 w223984 hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end w733392.L.w337289

namespace w733392.L

open WeierstrassCurve.Affine

theorem w243431 (w003997 : w733392.C.w988018) (hdiff : w733392.C.w722323) : w733392.L.w864513 := by
  intro L _ _ _ w702372 x1 w223984 h N O hN w472461 hU hx hy
  obtain ⟨hvx, w858467, hyv, w869344, hw, hl, hu⟩ :=
    w337289.w109038 w003997 hdiff w702372 x1 w223984 h N O hN w472461 hU hx hy
  obtain ⟨d, w764786, hdx, hdy⟩ := w337289.w917704 O x1 w223984 hx hy hw
  have hdl := w337289.w753031 O x1 w223984 hx hy d hw hdx hdy
  have w208548 := hdy
  rw [w337289.w814781] at w208548
  have w557215 := w337289.w782267 O x1 w223984 hx hy d w869344 hw hdx w208548 hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have w860464 := w337289.w532255 O x1 w223984 hx hy (w337289.w452268 O x1 w223984 hx hy) w702372 hl w869344 hw
  have w717890 : Point.some _ _ w860464 = Point.some x1 w223984 h :=
    w337289.w995339 (w337289.w287434 ..) (w337289.w718815 ..)
  obtain ⟨hi, hPi⟩ := w337289.w303251 O x1 w223984 hx hy (w337289.w452268 O x1 w223984 hx hy) w702372 hl w869344 w860464 m
    (fun j hj hjm => hu j hj (by omega))
  have w003307 : (m + 3) • Point.some x1 w223984 h = 0 := w472461 ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 w223984 h = -Point.some x1 w223984 h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact w003307
  rw [w717890, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, w651222, zero_mul, sub_zero] at hY
  have hh : w147219 O x1 w223984 hx hy (m + 3) = (w265440 O x1 w223984 hx hy (m + 2)).1 - v395442 O x1 w223984 hx hy := rfl
  have w954294 : w337289.w452268 O x1 w223984 hx hy (d (w147219 O x1 w223984 hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * w223984 := by
    rw [hh, map_sub, (w557215 m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, w337289.w718815, hY]
    push_cast; ring
  refine ⟨d, w764786, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i w802658 w999028
    rcases i with _ | _ | j
    · omega
    · show d (v395442 O x1 w223984 hx hy) = 2 * ((1 : ℕ) : w617383 O x1 w223984 hx hy) * w989778 O x1 w223984 hx hy ∧
        d (w989778 O x1 w223984 hx hy) = ((1 : ℕ) : w617383 O x1 w223984 hx hy) * w095404 O x1 w223984 hx hy (v395442 O x1 w223984 hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := w557215 j (fun j' hj' w223493 => hu j' hj' (by omega))
      rw [w337289.w814781]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : w337289.w452268 O x1 w223984 hx hy (w147219 O x1 w223984 hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, w337289.w287434, sub_self]
    exact this
  · exact w954294
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (w337289.w452268 O x1 w223984 hx hy (d (w147219 O x1 w223984 hx hy (m + 3)))) = 1
    obtain ⟨w291978, -⟩ := w337289.v537076 O (m + 3) hU.1
    rw [w954294, show -2 * ((m + 3 : ℕ) : L) * w223984 = -(2 * ((m + 3 : ℕ) : L) * w223984) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end w733392.L
