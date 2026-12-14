module
public import P.M34349
public import P.M07685
public import P.M40648
public import P.M25785

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w027878 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w439130.V.w618655.w991101 T w528699 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (w321856 : Fin d → T → MvPowerSeries T F)
    (w144612 : ∀ j t, w078076 x w (w321856 j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, w321856 j t * MvPowerSeries.pderiv t Y))
    (w663071 : ∀ j a,
      e (Z.v489398 ω a (V' j)) = algebraMap _ _ (∑ t, w321856 j t * w639837 ω o w w972207 a t))
    (w367615 : ∀ j I, V' j (Z.v455516 ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, w321856 j t * w639837 ω o w w972207 (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (w441057 : Fin d → T → MvPowerSeries T F),
      (∀ j t, w078076 x w (w441057 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, w441057 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.v455516 ω I₀ I) = 0) ∧ ∀ i j, Z.v489398 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.v489398 ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, w321856 j t * w639837 ω o w w972207 (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => w663071 j (P i)
  have w015760 : ∀ i j, w078076 x w (M i j) := fun i j =>
    w078076.v078602 _ fun t _ => (w144612 j t).mul (w484064 ω o hx hw0 w738511 hw w972207 (P i) t)
  have w344452 : IsUnit M.det := w248463 hP
  have w070485 : IsUnit N.det := isUnit_iff_ne_zero.mpr (w856101 _ hNM w344452)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    w176616 (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM w344452 l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * w321856 l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact w078076.v078602 _ fun l _ => (w078076.v169145 hw0 w015760 hP l j).mul (w144612 l t)
  · intro j y Y hy
    exact w328862 Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [w367615]
  · intro i j
    rw [v963597.w100593]
    calc ∑ l, N⁻¹ l j * Z.v489398 ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ w070485, Matrix.one_apply]

end w387988.w607049
