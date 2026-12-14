import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w534595 : w415924 := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [v398232.w457691]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have w314531 : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have w098450 := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap w314531
  have hinj : Function.Injective Q.ι := fun s t h => w098450 (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have w627974 : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ w169090 k (n • X.K + 0) := hq
    have h1 := (hC.w335429 k F _ _).1 hq'
    show Q.j q ∈ w169090 Q.Φ (n • Q.Y.K + 0)
    refine (hC.w335429 Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.w683356 P' with ⟨P, hP⟩ | w248070
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases w190203 : q = 0
      · left; rw [w190203, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left w190203
    · have hK0 := ((hK k F X hg Q).2 P' w248070).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact w248070 q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine w866021 (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [v398232.w457691, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (w627974 n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.w581873 k F _
    set w188202 := Module.finBasis k (X.R n 0) with w994756
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (w188202 l : F) with w826706
    have w573381 : LinearIndependent k v := w188202.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g w101753 l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) w573381
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← w101753, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have w477261 : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (w188202.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (w188202 l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact w627974 n q hq)
    have w179044 : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.w581873 Q.Φ Q.G _
    have w101753 : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).v957260 = n * (2 * w236986 k F - 2) := by
      rw [add_zero, w706039, hC.w350606 Q.Φ Q.G Q.Y, Q.w858492]
    have d2 : (n • X.K + 0).v957260 = n * (2 * w236986 k F - 2) := by
      rw [add_zero, w706039, hC.w350606 k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * w236986 k F - 2) + 1 - w236986 k F := by
      have := hC.w556807 Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.w858492]; nlinarith)
      rw [d1, Q.w858492] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * w236986 k F - 2) + 1 - w236986 k F := by
      have := hC.w556807 k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [w477261, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end w439130.w902588.v878938
