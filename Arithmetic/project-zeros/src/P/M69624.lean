module
public import P.M25422
import P.M83197

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

theorem w798958 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  w258630.w798958 τ φ v l

theorem w958036 : Nonempty τ.w166518 := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => w258630.w853375 τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have w641148 : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := w322504.w829093 𝒰 (fun i => (M i).tow924590)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (w641148 (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (v747052.w816899 fun i => U i t),
    fun a b h => ψ.mono (v747052.w201386.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← w258630.w744980 ψ v (fun k => v747052.w816899 fun i => U i (l k)), w258630.w669603, ← ψ.w048967,
    w258630.w096687]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (w641148 (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end w791443

end w357961
