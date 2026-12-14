module
public import P.M20256

public section

namespace w387988

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def w130631 (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma w520301 (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (w130631 W t w) = 0 := by
  simp [w130631, ht, hw]

private lemma w862963 (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ w130631 W t w - w130631 W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : w130631 W t w - w130631 W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [w130631]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma w526464 {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma w586359 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((w130631 W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact w520301 W ht ih

private lemma w789874 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (w130631 W t)^[k + 1] 0 - (w130631 W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := w862963 W ht (w586359 W ht (k + 1))
      (w586359 W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma w075305 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (w815056 : k ≤ m) :
    X ^ k ∣ (w130631 W t)^[m] 0 - (w130631 W t)^[k] 0 := by
  induction m, w815056 using Nat.le_induction with
  | base => simp
  | succ m w815056 ih =>
    have hs : (w130631 W t)^[m + 1] 0 - (w130631 W t)^[k] 0 =
        ((w130631 W t)^[m + 1] 0 - (w130631 W t)^[m] 0) +
          ((w130631 W t)^[m] 0 - (w130631 W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X w815056).trans (w789874 W ht m)) ih

private noncomputable def w388662 (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((w130631 W t)^[n + 1] 0)

private lemma w559350 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ w388662 W t - (w130631 W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (w075305 W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, w388662, coeff_mk, ← h, sub_self]

private lemma w983280 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (w388662 W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, w388662, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact w586359 W ht 1

private lemma w971910 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : w130631 W t (w388662 W t) = w388662 W t := by
  rw [← sub_eq_zero]
  refine w526464 fun n => ?_
  have h₁ := w862963 W ht (w983280 W ht)
    (w586359 W ht n) (w559350 W ht n)
  have h₂ := w559350 W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : w130631 W t (w388662 W t) - w388662 W t =
      (w130631 W t (w388662 W t) - w130631 W t ((w130631 W t)^[n] 0)) -
        (w388662 W t - w130631 W t ((w130631 W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma w320048 (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = w130631 W t w) (hf' : w' = w130631 W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine w526464 fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := w862963 W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem w916662 : w068282 := by
  intro A _ W t ht
  refine ⟨w388662 W t, ⟨ht, w983280 W ht,
    (w971910 W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact w320048 W ht hw (w983280 W ht) hf
    (w971910 W ht).symm

end w387988
