import P.M54950

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779)

namespace w895311

section Field
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem w324775 {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    w512847 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have w501155 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold w512847
  rw [w144377 (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (w501155 0) (w501155 1))
    convert w357515 p _ _ ne
  · intro v w573381
    rcases Finset.mem_insert.1 w573381 with rfl | w573381
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 w573381]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v w573381 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
    rw [w501155]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end w895311

open w895311 in
theorem w164158 : w895311 := by
  intro p _ _ V k z r σ hk hz
  have hc := v645675.w224038 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : w512847 p (v272779 _) z' σ = z 0 ⊞₂ z 1 := by
    rw [w324775 p hc z' (fun v w573381 => ite_eq_left_iff.2 fun h => absurd w573381 h) σ]
    simp [z']
  rw [← two]
  refine (w511303 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have w278090 : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w278090 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self, zero_add]
  exact sum

end w439130.E.w969710
