import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w930631

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w304544 {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K)
    (hD : ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)) :
    w172914 L p τ = ∑ j : Fin p → Fin n, (∏ a, D (j a) (τ a)) • w172914 L p (z ∘ j) := by
  classical
  have h := (exteriorPower.ιMulti K p (M := Ω[K⁄L])).toMultilinearMap.map_sum
    (fun a i => D i (τ a) • KaehlerDifferential.D L K (z i))
  have hτ : (fun a => KaehlerDifferential.D L K (τ a)) =
      fun a => ∑ i, D i (τ a) • KaehlerDifferential.D L K (z i) := funext fun a => hD (τ a)
  unfold w172914
  rw [hτ]
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (exteriorPower.ιMulti K p (M := Ω[K⁄L])).map_smul_univ _ _

theorem w660726 {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K)
    (σ : Equiv.Perm (Fin p)) :
    ∑ j : Fin p → Fin n, (Equiv.Perm.sign σ • ∏ i, D (j (σ i)) (τ i)) • w172914 L p (z ∘ j) =
      ∑ j : Fin p → Fin n, (∏ a, D (j a) (τ a)) • w172914 L p (z ∘ j) := by
  classical
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin n)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : w172914 L p (z ∘ (Equiv.arrowCongr σ (Equiv.refl (Fin n)) j)) =
      Equiv.Perm.sign σ.symm • w172914 L p (z ∘ j) := by
    unfold w172914
    exact (exteriorPower.ιMulti K p (M := Ω[K⁄L])).map_perm
      (fun i => KaehlerDifferential.D L K (z (j i))) σ.symm
  have hj : ∀ i, (Equiv.arrowCongr σ (Equiv.refl (Fin n)) j) (σ i) = j i := by
    intro i; simp [Equiv.arrowCongr_apply]
  simp only [hj]
  rw [hw, Equiv.Perm.sign_symm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem w758715 [CharZero K] {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K)
    (τ : Fin p → K)
    (hD : ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)) :
    w172914 L p τ = ∑ j : Fin p → Fin n,
      (v015178 (D ∘ j) τ / (p.factorial : K)) • w172914 L p (z ∘ j) := by
  classical
  have hp : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
  have key : ∑ j : Fin p → Fin n, v015178 (D ∘ j) τ • w172914 L p (z ∘ j) =
      (p.factorial : K) • w172914 L p τ := by
    simp only [v015178, Matrix.det_apply, Matrix.of_apply, Function.comp_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [w660726, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← w304544 D z τ hD]
    rw [← Nat.cast_smul_eq_nsmul K]
  calc w172914 L p τ = (p.factorial : K)⁻¹ • ((p.factorial : K) • w172914 L p τ) := by
        rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
    _ = _ := by
      rw [← key, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, div_eq_mul_inv, mul_comm]

end w930631

theorem w930631 : v120403 := by
  unfold v120403
  intro L K _ _ _ _ n p m D z τ f hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  classical
  unfold v440608
  rw [w930631.w758715 D z τ hD.2]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p (Ω[K⁄L]))).map_sum
    (fun (_ : Fin m) (j : Fin p → Fin n) =>
      (v015178 (D ∘ j) τ / (p.factorial : K)) • w172914 L p (z ∘ j))
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_smul, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_div_assoc]

end w439130.w633140
