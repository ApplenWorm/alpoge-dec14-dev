module

public import P.M88240
public import P.M17221
public import P.M32461

@[expose] public section

noncomputable section
namespace w357961
open w898840

universe u

theorem w322504.BaseChange.w266793 (P : Nat.Primes) [Fact P.1.Prime] {M : w322504.{u} (ZMod P.1)} {N : w322504.{u} (w637941 P)}
    (B : w322504.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (w637941 P)) (A : M.Sub ι) :
    w322504.w553964 (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = w322504.w553964 (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (w637941 P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (w637941 P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let w001921 : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (w637941 P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (w637941 P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : w001921.map F.val = t := by ext k i; rfl
  have h2 : (w001921.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (w001921 k i) : F) : w637941 P) = t k i ^ P.1
    change (((w001921 k i) ^ P.1 : F) : w637941 P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b w001921 A
  have r2 := B.reg F b (w001921.map σ) A
  have w731930 := w243546 (M := M) σ b b w001921 A
  rw [h1] at r1
  rw [h2] at r2
  change _ = w322504.w553964 (M := M) ((v747052.Sub.v361912 fun _ => A).map (w506487 b w001921)) at r1
  change _ = w322504.w553964 (M := M) ((v747052.Sub.v361912 fun _ => A).map (w506487 b (w001921.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' w731930

end w357961
