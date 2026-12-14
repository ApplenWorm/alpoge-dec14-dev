module
public import P.M03944
public import P.M02695
public import P.M50779
public import P.M58993
public import P.M80787

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w974134
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w417406 (V : M.Sub Unit) (v : Unit → K) : V.v345744 v ≤ V := by
  rw [v747052.Sub.v186788]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := v747052.Sub.w972515.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem w160239 (V : M.Sub Unit) {v : Unit → K} (w573381 : v () ≠ 0) : V ≤ V.v345744 v := by
  rw [v747052.Sub.v186788]
  intro x hx
  refine v747052.Sub.w972515.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ w573381, one_smul]

end w974134

theorem w526680 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P)

theorem w691212 (U : A.M.Sub Unit) : w613781.w858548 ω ι (w613781.ext Unit U) = A.red P U := by
  unfold w493996.w858548
  rw [w613781.w196184, v746865.w923937, w322504.w392540]
  obtain ⟨j, hj⟩ := w526680 ω ι
  apply le_antisymm
  · exact iSup_le fun d => w974134.w417406 _ _
  · refine (w974134.w160239 _ (v := fun k => w264314 ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [w264314] using hj

end w493996

end w883580.Field
