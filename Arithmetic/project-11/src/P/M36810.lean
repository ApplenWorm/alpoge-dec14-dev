import P.M30169

section

noncomputable section
namespace w403962.w322274.v879065.w623690
open Matrix Finset

theorem w795075 {F ι : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w)
    (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, w (f i) ≤ C) :
        w (∑ i ∈ s, f i) ≤ C := by
  induction s using Finset.cons_induction with
  | empty => simpa using hC
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hw _ _).trans (max_le (h a (mem_cons_self a s))
        (ih fun i hi => h i (mem_cons_of_mem hi)))

theorem w351025 {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (c : Fin n → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hM : ∀ a k, w (M a k) ≤ c k) :
    w M.det ≤ ∏ k, c k := by
  rw [det_apply']
  refine w795075 hw _ _ (prod_nonneg fun k _ => hc k) fun σ _ => ?_
  rw [map_mul, map_prod]
  have hσ : w ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hσ, one_mul]
  exact prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => hM _ _

end w403962.w322274.v879065.w623690

namespace w403962.w322274.v879065
open Matrix Finset

theorem w995768 : w623690 := by
  intro F _ w n A ρ g R hw hR hA w566525
  by_cases hg : ∀ k, g k = 0
  · have hM : A + vecMulVec ρ g = A := by ext a k; simp [vecMulVec_apply, hg]
    rw [hM]
    calc w A.det ≤ ∏ _k : Fin n, (1 : ℝ) :=
          w623690.w351025 hw A (fun _ => 1) (fun _ => zero_le_one) hA
      _ ≤ R := by simpa using hR
  push Not at hg
  obtain ⟨k₁, hk₁⟩ := hg
  obtain ⟨k₀, -, hk₀⟩ := exists_max_image univ (fun k => w (g k)) ⟨k₁, mem_univ _⟩
  have hg₀ : g k₀ ≠ 0 := by
    intro h
    have := hk₀ k₁ (mem_univ _)
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr (w.pos hk₁))
  let h : Fin n → F := fun k => if k = k₀ then 0 else -(g k / g k₀)
  let T : Matrix (Fin n) (Fin n) F := 1 + vecMulVec (Pi.single k₀ 1) h
  have hT : T.det = 1 := by
    have := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (Pi.single k₀ (1 : F)) h
    rw [← vecMulVec_eq] at this
    rw [this, dotProduct_single_one]
    simp [h]
  have hN : ∀ a k, ((A + vecMulVec ρ g) * T) a k =
      if k = k₀ then A a k₀ + ρ a * g k₀ else A a k - A a k₀ * (g k / g k₀) := by
    intro a k
    simp only [T, Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_single_one,
      Matrix.add_apply, vecMulVec_apply, h]
    split_ifs with hk
    · subst hk; simp
    · have hc : (A + vecMulVec ρ g).col k₀ a = A a k₀ + ρ a * g k₀ := rfl
      field_simp
      rw [hc]
      ring
  have w557112 : (A + vecMulVec ρ g).det = ((A + vecMulVec ρ g) * T).det := by
    rw [det_mul, hT, mul_one]
  rw [w557112]
  have w221876 : (0 : ℝ) ≤ R := zero_le_one.trans hR
  calc w ((A + vecMulVec ρ g) * T).det ≤ ∏ k, (if k = k₀ then R else 1) := by
        refine w623690.w351025 hw _ _
            (fun k => by split_ifs <;> linarith) fun a k => ?_
        rw [hN]
        split_ifs with hk
        · exact (hw _ _).trans (max_le ((hA a k₀).trans hR) (w566525 a k₀))
        · rw [sub_eq_add_neg]
          refine (hw _ _).trans (max_le (hA a k) ?_)
          rw [map_neg_eq_map, map_mul, map_div₀]
          simpa using mul_le_mul (hA a k₀) ((div_le_one (w.pos hg₀)).mpr (hk₀ k (mem_univ _)))
            (div_nonneg (w.nonneg _) (w.nonneg _)) zero_le_one
    _ = R := by simp [prod_ite_eq']

end w403962.w322274.v879065
