import P.M38405
import P.M28082
import P.M96284
import P.M83381
import P.M42673

noncomputable section
namespace w439130.w611278.Dual
open NumberField IsDedekindDomain

namespace v721114

theorem w764924 (K : IntermediateField ℚ w687479) (A : w864268 K)
    (hd : A.dim = 0) : A.w624199 := by
  obtain ⟨c⟩ := v790910.w674088 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : w687479 →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K w687479)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have w588651 : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, w588651 ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem w586105 {F : Type} [Field F] (A : w864268 F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.v777681) := by
  have h := w857937 F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ w221130 F A x (h.isAlgebraic x).isIntegral

theorem w025199 (K : IntermediateField ℚ w687479) [NumberField K] (A : w864268 K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.w428201 w := by
  obtain ⟨-, S, good⟩ := w595962.w143598 K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [w807688.w385141] using hm) hP⟩

end v721114

theorem w636743 : w848932 := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨v721114.w764924 K A hd,
    v721114.w586105 A hd⟩, v721114.w025199 K A⟩

end w439130.w611278.Dual
