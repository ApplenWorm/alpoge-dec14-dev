import Mathlib
import P.M77375

set_option autoImplicit false
noncomputable section
namespace w399838.w814828.v129527
open Polynomial

theorem w031100 (R : ℕ) (a : ℂ) (ha : w123946 R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine w581521.w851932.w443008 card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem w294527 : w890625 := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, w581521.w851932.w468006, w581521.w851932.w468006, w031100 R a ha σ]

end w399838.w814828.v129527
