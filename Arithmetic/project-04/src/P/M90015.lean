module
public import P.M66912
public import P.M25666
public import P.M89144
public import P.M31373
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma w134930 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : w262961 w v) (x : F) :
    w698702 w (algebraMap F L x) = w191320 (F := F) w * w698702 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold w698702 w191320
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma w278680 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma w813295 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : w384601 e σ 1) (a : Fin 2 → ZMod p) :
    σ (w267276 e 0 a) = w267276 e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← w278680 σ, hσ a, Matrix.one_mulVec]
  simp only [w267276, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w590867
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w541714 : w323510) (w410659 : w210971)
    (w146387 : w670075) (w403273 : w356851) (w376242 : w205310)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (w573381 : 0 < -w698702 v (w420111 W) ∧ -w698702 v (w420111 W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, w384601 P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * w698702 w y = w191320 (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < w191320 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have w462557 : w698702 w (algebraMap F L (w420111 W)) = w191320 (F := F) w * w698702 v (w420111 W) :=
    w134930 hwv _
  have w541685 : w698702 w (algebraMap F L (w420111 W)) < 0 := by
    rw [w462557]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := w749436 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057
    w417243 w513829 w541714 w410659 w146387 w403273 w376242 hΔ hp hζ P hwv w626395 w573381
  refine ⟨w267276 P.e 0 a - w267276 P.e 0 b, ?_, ?_,
    (p - 1) * w698702 v (w420111 W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have w918091 : w698702 w (0 : L) = 0 := by simp [w698702]
    rw [w918091, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, w813295 P.e hσ, w813295 P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, w462557]
    ring

end w387988
