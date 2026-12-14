import P.M55909

noncomputable section
namespace w439130.w906888.w731238.w151598
open w357961 w357961.w560388 w439130.w906888

namespace w060368

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem w423435 [DecidableEq ι] (a l : G.w536022 dep) :
    ((Pi.single a (1 : v608917 p) : G.w536022 dep → v608917 p) l).coeff 0 = (Pi.single a (1 : w080701.w702044 p) : G.w536022 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def w381272 (c : ι → w080701.w702044 p) : (G.w536022 dep → w080701.w702044 p) →ₗ[w080701.w702044 p] (G.w536022 dep → w080701.w702044 p) where
  toFun x α := x α + if α.2 then c α.1.v153197 * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem w286758 (c : ι → w080701.w702044 p) : LinearMap.ker (w381272 (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [w381272] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [w381272, hf] using congrFun h (β, true)

end w060368

open w060368 in
theorem w046119 : w060368 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.v099498 dep y fun α : G.w536022 dep => Pi.single α (1 : v608917 p)) α l).coeff 0) =
      w381272 (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (w080701.w702044 p) (G.w536022 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.v099498, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, w423435] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [w381272, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (w080701.w702044 p) (G.w536022 dep)).linearIndependent.map'
    (w381272 (dep := dep) fun i => (y i).coeff 0) (w286758 _)
  rw [← key] at h
  exact h

end w439130.w906888.w731238.w151598
