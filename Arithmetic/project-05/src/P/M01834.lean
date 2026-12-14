module
public import P.M39461
public import P.M60627

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {w528699 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem w132290 [CharZero F] (hx : w439130.V.w618655.w991101 T w528699 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (w441057 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w120671 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (w355875 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, w441057 j t * MvPowerSeries.pderiv t f))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (hψ : ∀ f, (ψ f : w975090 F d) = algebraMap _ (w975090 F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, w078076 x w (Q i))
    (w127002 : ∀ i j, ∑ t, w441057 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, w907635 (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).v282541 hx hw0 w738511 hw t⟩ = 0 := by
  have hsum := w047968 hx hw0 w738511 hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (w753350 Φ w w972207)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    w820427 w972207 w441057 Φ w120671 w355875 ψ hψ ⟨Q i, hQ i⟩ fun j => w127002 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem w358978 (hx : w439130.V.w618655.w991101 T w528699 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (w441057 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, w078076 x w (w441057 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, w441057 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      w282032 (hcU j) fun t =>
        (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, w907635 (t : ι)⟩) = ψ ⟨w441057 j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, w441057 j s * MvPowerSeries.pderiv s (w t) = w441057 j t
  have w170351 : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [w738511 t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [w170351, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem w352290 (hx : w439130.V.w618655.w991101 T w528699 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, w078076 x w (Q i))
    (w214103 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).v282541 hx hw0 w738511 hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (w787058 x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).v282541 hx hw0 w738511 hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (w787058 x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact w214103
  have w713276 : ψ M.det ≠ 0 := by
    intro h0
    have hinv : w078076 x w (M.det : MvPowerSeries T F)⁻¹ := w078076.v308409 hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : w787058 x w →+* w753350 Φ w w972207).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end w387988.w607049
