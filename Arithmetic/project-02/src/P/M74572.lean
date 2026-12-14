import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w894417 : w988740 := by
  intro hK k F _ _ _ b m ξ ρ δ i hρ hδ con w648733 s hs w573381
  have m1 : m ξ = 1 := by simpa using w648733 {1} fun _ => 1
  have w988070 : ξ ≠ 0 := fun h => by simp [h] at m1
  let D : ℕ → F →ₗ[k] F := fun j => (δ : F →ₗ[k] F) ^ j
  have w878712 : ∀ j f, D (j + 1) f = δ (D j f) := fun j f => by simp only [D, pow_succ']; rfl
  have Dc : ∀ j f, m (D j f) ≤ m f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact w878712 j f ▸ (con _).trans ih
  have w094225 : ∀ j (l : ℤ), D j (ξ ^ l) = (l : k) ^ j • ξ ^ l := fun j l => by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [w878712, ih, δ.map_smul, δ.leibniz_zpow, hδ, smul_eq_mul, zpow_sub_one₀ w988070, inv_mul_cancel_right₀ w988070,
        ← Int.cast_smul_eq_zsmul k, smul_smul, pow_succ]
  let lc := fun j : ℕ => Finsupp.linearCombination k fun x : ℤ × ℤ => (x.2 : k) ^ j • ξ ^ x.1
  have p1 : ∀ n : ℕ, ρ ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  obtain ⟨γ, g1, g2⟩ := w564769 (p := fun s => ∃ γ : ℤ × ℤ →₀ k,
      (∀ x, b (γ x) ≤ ρ ^ ((x.1 - x.2).natAbs + x.2.natAbs)) ∧ ∀ j, m (w656176 δ j s - lc j γ) ≤ ρ ^ i)
    (by
      rintro u ⟨α, a1, a2⟩ q ⟨β, w747348, w583709⟩
      have le : ∀ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) → m (α.sum fun j e => e • ξ ^ j) ≤ 1 := fun α h =>
        (w648733 _ _).trans_le (Finset.sup_le fun l _ => (h l).trans (p1 _))
      refine ⟨∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l), fun x => ?_, fun j => ?_⟩
      · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        refine b.map_sum_le fun a _ => b.map_sum_le fun l _ => ?_
        split_ifs with h
        · rw [← h, map_mul, pow_add, add_sub_cancel_right]
          exact mul_le_mul' (a1 a) (w747348 l)
        · simp
      · have e : lc j (∑ a ∈ α.support, ∑ l ∈ β.support, Finsupp.single (a + l, l) (α a * β l)) =
            (α.sum fun j e => e • ξ ^ j) * D j (β.sum fun j e => e • ξ ^ j) := by
          simp only [lc, map_sum, Finsupp.linearCombination_single, Finsupp.sum, map_smul, w094225, Finset.sum_mul_sum,
            zpow_add₀ w988070, smul_smul, smul_mul_smul_comm, mul_assoc]
        have w087246 : m q ≤ 1 := by simpa using m.map_add_le (w583709.trans (p1 i)) (le β w747348)
        have h1 := mul_le_mul' a2 ((Dc j q).trans w087246)
        have h2 := mul_le_mul' (le α a1) ((Dc j _).trans w583709)
        rw [← map_mul] at h1 h2
        convert m.map_add_le (h1.trans (mul_one _).le) (h2.trans (one_mul _).le) using 2
        rw [e, map_sub, show w656176 δ j (u ⊗ₜ[k] q) = u * D j q from by simp [w656176, D]]
        ring)
    ⟨0, by simp, by simp⟩
    (by
      rintro s t ⟨γ, g1, g2⟩ ⟨γ', w457809, w972280⟩
      refine ⟨γ + γ', fun x => b.map_add_le (g1 x) (w457809 x), fun j => ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact m.map_add_le (g2 j) (w972280 j))
    (by
      rintro s ⟨γ, g1, g2⟩
      exact ⟨-γ, fun x => by simpa using g1 x, fun j => by
        rw [map_neg, map_neg, neg_sub_neg, m.map_sub_swap]; exact g2 j⟩)
    hs
  have e : ∀ j, m (lc j γ) = (γ.support.image Prod.fst).sup fun N =>
      b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l)) := fun j => by
    rw [← w648733, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ Finset.subset_product _ (by simp),
      Finset.sum_product]
    simp only [Finset.sum_smul, smul_smul, mul_comm]
  have h1 : m (lc i γ) ≤ ρ ^ i := (e i).trans_le (Finset.sup_le fun N hN => hK k b ρ N i _ _ hρ (fun l => g1 (N, l))
    fun j hj => (Finset.le_sup (f := fun N => b (∑ l ∈ γ.support.image Prod.snd, (l : k) ^ j * γ (N, l))) hN).trans
      ((e j).ge.trans (by simpa [w069638.1 w573381 j hj] using g2 j)))
  simpa using m.map_add_le (g2 i) h1

end w439130.w902588.v878938
