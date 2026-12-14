module

public import Mathlib

@[expose] public section

namespace w387988

open Matrix

private theorem w970799 {K V α : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] (s : Finset α) (hs : s.card ≤ Fintype.card K)
    (W : α → Submodule K V) (h : ∀ v : V, ∃ i ∈ s, v ∈ W i) : ∃ i ∈ s, W i = ⊤ := by
  classical
  have := Fintype.ofFinite V
  by_contra! w713276
  obtain ⟨i₀, hi₀, -⟩ := h 0
  set q := Fintype.card K
  set n := Module.finrank K V
  have hq : 1 < q := Fintype.one_lt_card
  have hlt : ∀ i ∈ s, Module.finrank K (W i) < n := fun i hi => Submodule.finrank_lt (w713276 i hi)
  have hn : 1 ≤ n := by have := hlt i₀ hi₀; omega
  have hW : ∀ i ∈ s, ((Finset.univ.filter (· ∈ W i)).erase 0).card ≤ q ^ (n - 1) - 1 := by
    intro i hi
    have hc : (Finset.univ.filter (· ∈ W i)).card = q ^ Module.finrank K (W i) := by
      rw [← Fintype.card_subtype, ← Module.card_eq_pow_finrank (K := K) (V := W i)]
    have hle : q ^ Module.finrank K (W i) ≤ q ^ (n - 1) :=
      Nat.pow_le_pow_right (by omega) (by have := hlt i hi; omega)
    rw [Finset.card_erase_of_mem (by simp [(W i).zero_mem])]
    omega
  have hsub : Finset.univ.erase (0 : V) ⊆
      s.biUnion (fun i => (Finset.univ.filter (· ∈ W i)).erase 0) := by
    intro v w573381
    obtain ⟨i, hi, w731994⟩ := h v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at w573381
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, w573381, w731994⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hW))
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, show Fintype.card V = q ^ n from Module.card_eq_pow_finrank] at h1
  have h2 : s.card * (q ^ (n - 1) - 1) ≤ q * (q ^ (n - 1) - 1) := Nat.mul_le_mul_right _ hs
  have h3 : q * q ^ (n - 1) = q ^ n := by rw [← pow_succ']; congr 1; omega
  have h4 : q * (q ^ (n - 1) - 1) = q ^ n - q := by rw [Nat.mul_sub_one, h3]
  have h5 : q ≤ q ^ n := by
    rw [← h3]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  omega

theorem w199231 {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (μ : Finset (Matrix ι ι K)) (hμ : μ.card ≤ Fintype.card K)
    (M M' : Matrix ι ι K) (h : ∀ a : ι → K, ∃ u ∈ μ, M *ᵥ a = (u * M') *ᵥ a) :
    ∃ u ∈ μ, M = u * M' := by
  classical
  obtain ⟨u, hu, htop⟩ := w970799 μ hμ
    (fun u => LinearMap.ker (Matrix.toLin' (M - u * M'))) fun a => by
      obtain ⟨u, hu, hua⟩ := h a
      exact ⟨u, hu, by simp [hua]⟩
  refine ⟨u, hu, sub_eq_zero.mp (Matrix.toLin'.injective ?_)⟩
  rw [LinearMap.ker_eq_top] at htop
  rw [htop, map_zero]

end w387988
