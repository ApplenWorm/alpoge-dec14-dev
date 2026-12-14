module
public import P.M26028
public import P.M17294
import P.M54693

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), v747052.v968609 𝒰 ι S → v747052.v968609 𝒰' κ T →
    w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : v999155 M k)
    (hE : ∀ v a, v747052.v968609 𝒰 Unit ((E.z v).step a)) (w745764 : ∀ v a, v747052.v968609 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.v565840.v892529 p = E.v565840.v892529 p ⊞₂ E'.v565840.v892529 p := by
  let D : v999155 M k := ⟨E''.g, E''.det, E''.w560302, E''.z, fun v => E.R v + E'.R v,
    fun v => by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : w689281.w192698 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT => h S T hS hT, word := hE, w419103 := w745764, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ => rfl }
  simpa [hs.add hp] using w519466 D E'' (.refl _) 0 (fun _ => ⟨1, by simp [D]⟩) (fun _ => by simp [D])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end w904492
end w357961
