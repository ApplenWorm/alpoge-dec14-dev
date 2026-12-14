import P.M53693
import P.M88826
import P.M39144

open Module Matrix w242173.K w123946 w892023
open w217432
open scoped InnerProductSpace
noncomputable section
namespace w357067

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : w870640} [NumberField M] {e : w340002 →+* ℂ} {ε : ℚ → w340002}

theorem w405206 : w270328 Ω Ω (LinearMap.id : w811617 n →ₗ[ℚ] w811617 n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem w387953 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : w811617 n →ₗ[ℚ] w811617 n'}
    {ψ : w811617 n' →ₗ[ℚ] w811617 m} (k : w270328 Ω Ω' φ) (k' : w270328 Ω' W ψ) : w270328 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : w811617 (m i) →ₗ[ℚ] w811617 (Σ i, m i) where
  toFun a := v569708 (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem w706640 (i j : ι) (a : w811617 (m j)) : w314679 i (inj j a) = Pi.single (M := fun i => w811617 (m i)) j a i :=
  rfl

theorem w931678 (i : ι) : w270328 (blockDiagonal' W) (W i) (w314679 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (w166971 (v382633 a) i).symm⟩

theorem w977026 (i : ι) : w270328 (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (w166971 (Ω := W) (v382633 (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => w858142 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem w592463 (y : ∀ i, w811617 (m i) →ₗ[ℚ] w811617 (m i)) (i a) : w314679 i (w259928 y a) = y i (w314679 i a) := rfl

end

end w357067

end
