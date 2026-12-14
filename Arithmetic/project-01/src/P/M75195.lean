module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w886946
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra w687479 ℂ] {K L : w186652} {A : w864268 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ}

theorem w064056 (𝒞 : v748001 A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent w687479 (v456095 𝒞.p 𝒞.f b)) (i : ι) : w779523 (v456095 𝒞.p 𝒞.f b) (v455516 𝒞.p 𝒞.f b i) := by
  obtain ⟨u₀, l, Φ, hE⟩ := 𝒞.equations
  obtain ⟨w214820, w432456⟩ := hE i
  set u := v456095 𝒞.p 𝒞.f b
  set F : IntermediateField w687479 ℂ := adjoin w687479 (Set.range u)
  let v : Fin G → F := fun j => ⟨u j, subset_adjoin w687479 _ ⟨j, rfl⟩⟩
  have w107972 : ∀ P : MvPolynomial (Fin G) w687479,
      MvPolynomial.aeval u P = algebraMap F ℂ (MvPolynomial.aeval v P) := fun P =>
    MvPolynomial.aeval_algebraMap_apply ℂ v P
  have hl : l i ≠ 0 := by
    intro h
    obtain ⟨c, -, hc⟩ := w214820.leading
    rw [h, map_zero, zero_mul] at hc
    exact 𝒞.ne (Nat.cast_eq_zero.mp hc.symm)
  have hc : MvPolynomial.aeval u (l i) ≠ 0 := fun h =>
    hl (algebraicIndependent_iff_injective_aeval.mp hu (h.trans (map_zero _).symm))
  have hcomp : (algebraMap F ℂ).comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval u).toRingHom :=
    RingHom.ext fun P => (w107972 P).symm
  have hz : IsIntegral F (MvPolynomial.aeval u (l i) * v455516 𝒞.p 𝒞.f b i) := by
    refine ⟨(Φ i).map (MvPolynomial.aeval v).toRingHom, w214820.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact w432456 b hb
  have hA : MvPolynomial.aeval u (l i) ∈ algebraicClosure F ℂ := by
    rw [w107972]
    exact (algebraicClosure F ℂ).algebraMap_mem _
  have hr : v455516 𝒞.p 𝒞.f b i = MvPolynomial.aeval u (l i) * v455516 𝒞.p 𝒞.f b i / MvPolynomial.aeval u (l i) :=
    (mul_div_cancel_left₀ _ hc).symm
  change IsAlgebraic F _
  rw [← mem_algebraicClosure_iff, hr]
  exact div_mem (mem_algebraicClosure_iff'.mpr hz) hA

theorem w854992 (𝒞 : v748001 A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent w687479 (v456095 𝒞.p 𝒞.f b)) :
    ∀ y ∈ adjoin w687479 (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2), w779523 (v456095 𝒞.p 𝒞.f b) y := by
  set F : IntermediateField w687479 ℂ := adjoin w687479 (Set.range (v456095 𝒞.p 𝒞.f b))
  have hle : adjoin w687479 (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2) ≤
      (algebraicClosure F ℂ).restrictScalars w687479 := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rw [← div_div_div_cancel_right₀ hb (𝒞.p b a.1) (𝒞.p b a.2)]
    exact div_mem (mem_algebraicClosure_iff.mpr (w064056 𝒞 hb hu a.1))
      (mem_algebraicClosure_iff.mpr (w064056 𝒞 hb hu a.2))
  intro y hy
  have h := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h
  exact h

end w439130.w611278.v274497.w886946
