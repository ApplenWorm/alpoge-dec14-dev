module
public import P.M56321

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w615998
open MvPolynomial w439130.V.w618655

private theorem w467101 {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : w440010 w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := w153739 q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem w452475 {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : w440010 c W) (h₂ : w440010 W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let w249014 : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let w213160 : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := w249014.range
  let f : MvPolynomial γ ℚ →+* T := w249014.rangeRestrict.toRingHom
  have hf : Function.Surjective f := w249014.rangeRestrict_surjective
  have w441061 : RingHom.ker f ≤ RingHom.ker w213160.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact w467101 h₁ q (congrArg Subtype.val hq)
  let w652736 : T →+* L := f.liftOfSurjective hf ⟨w213160.toRingHom, w441061⟩
  have w807459 : ∀ q, w652736 (f q) = w213160 q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective w652736 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [w807459] at ht
    exact Subtype.ext (w467101 h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, w249014]
  rw [hj, IsFractionRing.lift_algebraMap, w807459]
  simp [w213160]

end w615998
end w387988.w430892
