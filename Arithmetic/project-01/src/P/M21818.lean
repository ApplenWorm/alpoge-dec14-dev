import Mathlib
import P.M11158
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.F.w273014

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def w157480 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : w300491 W), fr.v749107 (P + Q) = fr.v749107 P + fr.v749107 Q

variable {K : Type} [Field K] [CharZero K]

local notation "w702044" => AlgebraicClosure K

theorem w038945 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) :
    (w651222 l).toAffine.map (σ : w702044 →+* w702044) = w651222 l := by
  ext <;> simp [w651222, v150566, hl]

theorem w286902 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) (x y : w702044) :
    (w651222 l).toAffine.Nonsingular (σ x) (σ y) ↔ (w651222 l).toAffine.Nonsingular x y := by
  have := map_nonsingular (w651222 l).toAffine (f := (σ : w702044 →+* w702044)) σ.injective x y
  rw [w038945 σ hl] at this
  exact this

def conj {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) :
    (w651222 l).toAffine.Point → (w651222 l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((w286902 σ hl x y).2 h)

theorem w374110 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem w216900 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem w698871 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) (Q : (w651222 l).toAffine.Point) :
    conj σ hl (conj σ.symm (w216900 σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem w060029 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) (Q : (w651222 l).toAffine.Point) :
    conj σ.symm (w216900 σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem w496453 {l : w702044} (σ : w702044 ≃ₐ[K] w702044) (hl : σ l = l) (Q : (w651222 l).toAffine.Point) :
    w972207 (conj σ hl Q) = σ (w972207 Q) := by
  cases Q with
  | zero => simp [conj, w972207]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem w481676 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem w472814 (fr : Frame W) : fr.v407895 ≠ 0 := by
  intro h
  have w754179 : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj w754179) (by decide)

theorem w246104 (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact w472814 fr (by rw [Frame.v407895, ← this]; ring)

theorem w195882 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem w775808 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) (x : w702044) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.v407895, map_div₀, he]

theorem w192266 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : w702044) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.v407895, map_div₀, map_ofNat, he, hs]

theorem w659259 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : w702044) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.v407895 = fr.v407895 := by simp [Frame.v407895, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem w427019 (σ : w702044 ≃ₐ[K] w702044) (x y : w702044) (h : (W.toAffine⁄w702044).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄w702044).Nonsingular (σ x) (σ y), w670872 W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : w702044 →ₐ[K] w702044) h⟩

theorem w978869 (l : w702044) (a b : w702044) :
    (w651222 l).toAffine.Nonsingular a (-b) ↔ (w651222 l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, w651222]

theorem w081481 (fr : Frame W) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) (R : w300491 W) :
    conj σ (w481676 fr σ he) (fr.v749107 R) = fr.v749107 (w670872 W σ R) ∨
      conj σ (w481676 fr σ he) (fr.v749107 R) = -fr.v749107 (w670872 W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.v749107 0) = fr.v749107 (w670872 W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := w427019 σ x y h
    rw [hg]
    rcases w195882 fr σ he with hs | hs
    · left
      simp only [Frame.v749107]
      by_cases hN : (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (w651222 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← w775808 fr σ he, ← w192266 fr σ he hs]
          exact (w286902 σ (w481676 fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, w775808 fr σ he, w192266 fr σ he hs]
      · have hN' : ¬ (w651222 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← w775808 fr σ he, ← w192266 fr σ he hs, w286902 σ (w481676 fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.v749107]
      by_cases hN : (w651222 fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (w651222 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (w286902 σ (w481676 fr σ he) _ _).2 hN
          rw [w775808 fr σ he, w659259 fr σ he hs] at this
          exact (w978869 _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, w775808 fr σ he, w659259 fr σ he hs, negY, w651222]
      · have hN' : ¬ (w651222 fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← w286902 σ (w481676 fr σ he), w775808 fr σ he, w659259 fr σ he hs]
          exact (w978869 _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem w912517 (w081924 : w157480) (fr : Frame W) (k : ℤ) (R : w300491 W) : fr.v749107 (k • R) = k • fr.v749107 R :=
  map_zsmul (AddMonoidHom.mk' fr.v749107 (w081924 K W fr)) k R

theorem w072147 (w081924 : w157480) {N : ℕ} {T : w300491 W} (hS : w192698 W N T) (fr : Frame W) (n : ℕ)
    (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (w481676 fr σ he)) (w571884 fr.lam (fr.w915899 N T n))
      (w571884 fr.lam (fr.w915899 N T n)) := by
  intro Q hQ
  obtain ⟨w611706, w307765⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 w611706
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : w670872 W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← w912517 w081924 fr k]
    rcases w081481 fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, w912517 w081924 fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, w912517 w081924 fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply w307765
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← w060029 σ (w481676 fr σ he) Q, h0]
    rfl

theorem w566411 (w081924 : w157480) {N : ℕ} {T : w300491 W} (hS : w192698 W N T) (fr : Frame W) (n : ℕ)
    (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (w481676 fr σ he)) (w571884 fr.lam (fr.w915899 N T n))
      (w571884 fr.lam (fr.w915899 N T n)) := by
  have w681963 : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨w072147 w081924 hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← w060029 σ (w481676 fr σ he) a, hab, w060029]
  · exact ⟨conj σ.symm (w216900 σ (w481676 fr σ he)) Q, w072147 w081924 hS fr n σ.symm w681963 hQ,
      w698871 σ (w481676 fr σ he) Q⟩

theorem w226995 (w081924 : w157480) {N : ℕ} {T : w300491 W} (hS : w192698 W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (w571884 fr.lam (fr.w915899 N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← w912517 w081924 fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem w374341 (w081924 : w157480) {N : ℕ} {T : w300491 W} (hS : w192698 W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : w702044 ≃ₐ[K] w702044) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((w962158 fr.lam (fr.w915899 N T n)).coeff i) = (w962158 fr.lam (fr.w915899 N T n)).coeff i := by
  have w428092 : (w962158 fr.lam (fr.w915899 N T n)).map (σ : w702044 →+* w702044) = w962158 fr.lam (fr.w915899 N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : w702044 ≃+* w702044)).toMulEquiv
      (fun Q => X - C (w972207 Q)) (w226995 w081924 hS fr hn)
    show (Polynomial.mapEquiv (σ : w702044 ≃+* w702044)).toMulEquiv
        (∏ᶠ Q ∈ w571884 fr.lam (fr.w915899 N T n), (X - C (w972207 Q))) =
      ∏ᶠ Q ∈ w571884 fr.lam (fr.w915899 N T n), (X - C (w972207 Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (w481676 fr σ he)) (w566411 w081924 hS fr n σ he)
    intro Q _
    simp [w496453]
  have := congrArg (fun p => p.coeff i) w428092
  simpa [Polynomial.coeff_map] using this

end Main

theorem w890675 (w081924 : w157480) : w586409 := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (w646443 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact w374341 w081924 hS fr hn σ (fun j => hσ _ (fr.w976230 j)) i

end

end w733392.F.w273014
