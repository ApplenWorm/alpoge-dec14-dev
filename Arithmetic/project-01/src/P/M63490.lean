module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

private theorem w890030 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    exteriorPower.ιMulti R n (fun i => ∑ l, A i l • w l) =
      A.det • exteriorPower.ιMulti R n w := by
  let f : (Fin n → R) →ₗ[R] M := ∑ l, (LinearMap.proj l).smulRight (w l)
  have hf : ∀ v, f v = ∑ l, v l • w l := fun v => by simp [f]
  let g := (exteriorPower.ιMulti R n).compLinearMap f
  have key : g = (Pi.basisFun R (Fin n)).det.smulRight (g (Pi.basisFun R (Fin n))) := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun i h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change g (⇑(Pi.basisFun R (Fin n)) ∘ σ) =
      (Pi.basisFun R (Fin n)).det.smulRight (g (Pi.basisFun R (Fin n)))
        (⇑(Pi.basisFun R (Fin n)) ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self, -Pi.basisFun_det]
  have hb : g (Pi.basisFun R (Fin n)) = exteriorPower.ιMulti R n w := by
    simp only [g, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    simp [hf, Pi.single_apply]
  have hA : exteriorPower.ιMulti R n (fun i => ∑ l, A i l • w l) = g (fun i => A i) := by
    simp only [g, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    exact (hf _).symm
  rw [hA, key, AlternatingMap.smulRight_apply, hb, Pi.basisFun_det_apply]
  rfl

theorem w514467 : w486553 := by
  intro k K O _ _ _ _ _ n y hy T c a
  choose C hC using hy
  refine ⟨∑ τ, c τ * (Matrix.of fun i l => C (a τ i) l).det, ?_⟩
  have h : ∀ τ, exteriorPower.ιMulti K n
      (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
      algebraMap O K (Matrix.of fun i l => C (a τ i) l).det • exteriorPower.ιMulti K n
        (fun i => KaehlerDifferential.D k K (algebraMap O K (y i))) := by
    intro τ
    have := w890030 (Matrix.of fun i l => algebraMap O K (C (a τ i) l))
      (fun l => KaehlerDifferential.D k K (algebraMap O K (y l)))
    simp only [Matrix.of_apply] at this
    have e : (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) = fun i =>
        ∑ l, algebraMap O K (C (a τ i) l) • KaehlerDifferential.D k K (algebraMap O K (y l)) :=
      funext fun i => hC (a τ i)
    rw [e, this, RingHom.map_det]
    rfl
  simp_rw [h, smul_smul, ← Finset.sum_smul, map_sum, map_mul]

end w439130.V.w052580
