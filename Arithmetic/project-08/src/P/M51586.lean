module

public import P.M17294
import P.M14778

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

inductive v776857 {M : w322504.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → v776857 B ι (⨆ k, v747052.Sub.v345744 (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      v776857 B ι ((⨆ i, v747052.Sub.v345744 (Pi.single i 1) (U i)) ⊓ v747052.Sub.v663963 v ⊥)

section
variable {M : w322504.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem w789967 (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (v747052.Sub.v361912 U).map t = (⨆ j, v747052.Sub.v345744 (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (w322504.w191203 (fun i j => t i ((), j)) U).symm

private theorem w270472 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    v776857 B ρ ((v747052.Sub.v361912 U).map t) :=
  w789967 t U ▸ v776857.sum (fun i j => t i ((), j)) U hU

private theorem w928820 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    v776857 B (Unit × J) (v747052.Sub.v361912 U ⊓ v747052.Sub.v663963 t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, v747052.Sub.v345744 (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = v747052.Sub.v361912 U := by
    rw [← v747052.Sub.v117787 (v747052.Sub.v361912 U), w789967, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (v747052.Sub.v345744 · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ v776857.ker t (fun i => U i.2) fun i => hU i.2

private theorem w961480 {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), v776857 B ρ S → w347029.v844389 T S) {S : M.Sub ι} (hS : v747052.v968609 B ι S) :
    w347029.v844389 T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.v666667
  exact w347029.w692983 (fun t => h _ (w270472 hU t)) (fun t => h _ (w928820 hU t)) k p

end

theorem w081954 {M : w322504.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), v776857 B ι S → v776857 B' κ T →
      w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : v747052.v968609 B ι S)
    (hT : v747052.v968609 B' κ T) : w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), v776857 B' ρ T → w347029.v844389 S T := fun T hT => by
    have : w347029.v844389 T S := w961480 (fun A hA => h A T hA hT) hS
    rw [w347029.v844389, w347029.w797497, this, mul_comm]
  rw [w347029.w797497, w961480 left hT, mul_comm]

end w357961.v174784
