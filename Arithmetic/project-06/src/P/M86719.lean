module

public import P.M28899
public import P.M84084
public import P.M80859
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace w243448

theorem w341257 (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (w875505 m τ).coeff k = P.eval (w695924 τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [w875505, w579006]
  have w728137 : ∀ τ, w875505 m τ =
      ((Finset.univ.val.map fun x : w579006 m ↦ w695924 (w476284 x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, w875505, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : w579006 m ↦
      w695924 (w476284 x τ)) = (w579006 m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (w579006 m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, w728137]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : w579006 m ↦ w546523 x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (w579006 m), ∀ (i : w579006 m) τ,
      w695924 (w476284 i (γ • τ)) = w695924 (w476284 (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := w994974 m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, w280800]⟩
  obtain ⟨Q, -, -, hQ⟩ := w572517 (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := w579006 m) (F := fun x τ ↦ w695924 (w476284 x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((w579006 m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((w579006 m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [w728137, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end w243448
