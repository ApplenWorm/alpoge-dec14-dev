module
public import P.M34349
public import P.M01834
public import P.M65688

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {w528699 : ι → MvPolynomial ι ℤ} {x : ι → F}
  {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}

private theorem w485899 {E L : Type} [Field E] [Field L] [Algebra E L]
    (S : Set L) :
    IntermediateField.adjoin E (((↑) : IntermediateField.adjoin E S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  exact fun s hs => ⟨⟨s, IntermediateField.subset_adjoin E S hs⟩, rfl⟩

theorem w777072 [CharZero F] (ω : w352902 ρ) (o : Fin (r + 1))
    (hx : w439130.V.w618655.w991101 T w528699 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (w441057 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, w078076 x w (w441057 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w120671 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (w355875 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, w441057 j t * MvPowerSeries.pderiv t f))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (hψ : ∀ f, (ψ f : w975090 F d) = algebraMap _ (w975090 F d) (Φ f))
    (Θ : Fin d → Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, w441057 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      w282032 (hcU j) fun t =>
        (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, w078076 x w (Q i))
    (w127002 : ∀ i j, ∑ t, w441057 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (w214103 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, w441057 j t * w639837 ω o w w972207 (P i) t = if i = j then 1 else 0)
    (D : Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207)) :
    ∃ a : Fin d → w753350 Φ w w972207, ∀ m, D m = ∑ j, a j * Θ j m := by
  classical
  let A : Matrix (Fin c) T (w753350 Φ w w972207) := Matrix.of fun i t =>
    ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).v282541 hx hw0 w738511 hw t⟩
  let u : Fin d → T → w753350 Φ w w972207 := fun j t => ψ ⟨w441057 j t, hcU j t⟩
  let B : Matrix (Fin d) T (w753350 Φ w w972207) := Matrix.of fun i t =>
    ψ ⟨w639837 ω o w w972207 (P i) t, w484064 ω o hx hw0 w738511 hw w972207 (P i) t⟩
  let y : T → w753350 Φ w w972207 := fun t => D (ψ ⟨w t, w907635 (t : ι)⟩)
  have w329882 := w358978 hx hw0 w738511 hw w972207 w441057 hcU Φ ψ Θ hΘ
  have hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0 :=
    w352290 hx hw0 w738511 hw w972207 Φ ψ C Q hQ w214103
  have hu : ∀ j, A.mulVec (u j) = 0 := by
    intro j
    funext i
    have h := w132290 hx hw0 w738511 hw w972207 w441057 Φ w120671 w355875 ψ hψ Q hQ w127002 (Θ j) i
    simp only [w329882] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, u, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ i j, (B.mulVec (u j)) i = if i = j then 1 else 0 := by
    intro i j
    have e : (∑ t, (⟨w639837 ω o w w972207 (P i) t,
        w484064 ω o hx hw0 w738511 hw w972207 (P i) t⟩ : w787058 x w) *
        ⟨w441057 j t, hcU j t⟩) = if i = j then 1 else 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, hP i j]
      split_ifs <;> simp
    have e' := congrArg ψ e
    simp only [map_sum, map_mul] at e'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B, u]
    rw [e']
    split_ifs <;> simp
  have hy : A.mulVec y = 0 := by
    funext i
    have h := w132290 hx hw0 w738511 hw w972207 w441057 Φ w120671 w355875 ψ hψ Q hQ w127002 D i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, y, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have w754174 := w655251 C A hA u hu B hB hy
  refine ⟨B.mulVec y, ?_⟩
  set a := B.mulVec y
  let D' : Derivation (AlgebraicClosure F) (w753350 Φ w w972207) (w753350 Φ w w972207) :=
    Derivation.mk'
      { toFun := fun m => ∑ j, a j * Θ j m
        map_add' := fun m m' => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun e m => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [(Θ j).map_smul, mul_smul_comm] }
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hD' : ∀ m, D' m = ∑ j, a j * Θ j m := fun m => rfl
  have w721131 : ∀ t : T,
      D (ψ ⟨w t, w907635 (t : ι)⟩) = D' (ψ ⟨w t, w907635 (t : ι)⟩) := by
    intro t
    rw [hD']
    have h := congrFun w754174 t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [w329882]
    exact h
  have hreg : ∀ f, D (ψ f) = D' (ψ f) := by
    intro f
    have h1 : D (ψ f) = ∑ t : T, D (ψ ⟨w t, w907635 (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩ :=
      w047968 hx hw0 w738511 hw ψ (D.restrictScalars F) f
    have h2 : D' (ψ f) = ∑ t : T, D' (ψ ⟨w t, w907635 (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (w531138.mp f.2).v282541 hx hw0 w738511 hw t⟩ :=
      w047968 hx hw0 w738511 hw ψ (D'.restrictScalars F) f
    rw [h1, h2]
    simp only [w721131]
  have w065424 : D = D' := by
    refine w606278 (w485899 _) ?_
    rintro s ⟨l, hl⟩
    have hs : s = ψ ⟨w (w972207 l), w907635 (w972207 l)⟩ := Subtype.ext (by rw [hψ]; exact hl.symm)
    rw [hs]
    exact hreg _
  intro m
  rw [← hD', ← w065424]

end w387988.w607049
