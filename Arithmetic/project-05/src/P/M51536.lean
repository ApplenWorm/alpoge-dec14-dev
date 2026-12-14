module
public import P.M76276

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

private theorem w359670 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (w972207 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (w972207 l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [w654995]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (w972207 l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem w557651 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (w972207 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (w068361 : Z.o = o)
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (ν : Fin Z.n ≃ T)
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.v489398 ω a (Z.D s)) = algebraMap _ _ (w639837 ω o w w972207 a (ν s)) := by
  subst w068361
  simp only [v963597.v489398, w639837, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w359670 Z T w w972207 e w654995, w070465 s _ _ (w654995 l)]

theorem w293547 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (w972207 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (w068361 : Z.o = o)
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (V : Derivation ℚ Z.K Z.K)
    (w246706 : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, w246706 t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.v489398 ω a V) = algebraMap _ _ (∑ t, w246706 t * w639837 ω o w w972207 a t) := by
  subst w068361
  simp only [v963597.v489398, w639837, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w359670 Z T w w972207 e w654995, hV _ _ (w654995 l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem w025233 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (w972207 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (w068361 : Z.o = o)
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (ν : Fin Z.n ≃ T)
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I) = algebraMap _ _ (w030988 ω o w w972207 ν I) := by
  simp only [v963597.v015178, w030988, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [w557651 ω o Z T w w972207 e w068361 w654995 ν w070465]

theorem w888234 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (w972207 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (w068361 : Z.o = o)
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) (ν : Fin Z.n ≃ T)
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (w030988 ω o w w972207 ν I₀) ≠ 0) :
    e (Z.v455516 ω I₀ I) = algebraMap _ _ (w094978 ω o w w972207 ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (w030988 ω o w w972207 ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (w030988 ω o w w972207 ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [v963597.v455516, map_div₀, w025233 ω o Z T w w972207 e w068361 w654995 ν w070465,
    w025233 ω o Z T w w972207 e w068361 w654995 ν w070465, w094978, map_mul, hinv, div_eq_mul_inv]

theorem w412028 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (w972207 : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (w654995 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (w972207 l))) {d : ℕ} (w178794 : ι)
    (hcov : ∀ i, i = w178794 ∨ ∃ l, i = w972207 l) (x : ι → F)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (w441057 : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, w441057 j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', w441057 i t' * MvPowerSeries.pderiv t' (w441057 j t) =
      ∑ t', w441057 j t' * MvPowerSeries.pderiv t' (w441057 i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [w738511 t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, w162378, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [w654995 l, ← hl]
    have w316239 : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (w441057 j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (w316239 j), ← hV j _ _ (w316239 i), hc]

end w387988.w607049
