module
public import P.M21340

@[expose] public section

noncomputable section
namespace w439130.w979832.w041480
open w439130.w979832 w439130.w979832.w483981

namespace w115413

private lemma w760206 {m : ℕ} {x : Fin 4 → ℤ} (hx : x ⬝ᵥ x = m) : x ∈ w141157 4 m := by
  have hsq : ∀ i, x i ^ 2 ≤ m := fun i => by
    rw [← hx, dotProduct]
    simpa [sq] using Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩, hx⟩
  · have h := Int.le_self_sq (-x i)
    rw [neg_sq] at h
    linarith [hsq i]
  · exact (Int.le_self_sq (x i)).trans (hsq i)

private lemma w399621 {S L : Finset (Fin 4 → ℤ)} (h : S ⊆ L)
    (g : (Fin 4 → ℤ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (hg : ∀ x₁ x₂ x₃ x₄, 0 ≤ g x₁ x₂ x₃ x₄) :
    ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, g x₁ x₂ x₃ x₄ ≤
      ∑ x₁ ∈ L, ∑ x₂ ∈ L, ∑ x₃ ∈ L, ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ := by
  have h4 : ∀ x₁ x₂ x₃, 0 ≤ ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ := fun _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _ _
  have h3 : ∀ x₁ x₂, 0 ≤ ∑ x₃ ∈ L, ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ := fun _ _ => Finset.sum_nonneg fun _ _ => h4 _ _ _
  have h2 : ∀ x₁, 0 ≤ ∑ x₂ ∈ L, ∑ x₃ ∈ L, ∑ x₄ ∈ L, g x₁ x₂ x₃ x₄ :=
    fun _ => Finset.sum_nonneg fun _ _ => h3 _ _
  refine (Finset.sum_le_sum fun x₁ _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => h2 _)
  refine (Finset.sum_le_sum fun x₂ _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => h3 _ _)
  refine (Finset.sum_le_sum fun x₃ _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => h4 _ _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hg _ _ _ _

private lemma w532291 (S : Finset (Fin 4 → ℤ)) (a : (Fin 4 → ℤ) → ℂ) :
    ∑ y ∈ (S ×ˢ S).image (fun p => p.1 + p.2), ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
        if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0 := by
  set b : (Fin 4 → ℤ) × (Fin 4 → ℤ) → ℝ := fun p => ‖a p.1‖ * ‖a p.2‖ with hb
  have w424931 : ∀ y, ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), b p) ^ 2 := fun y => by
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [hb]
  refine (Finset.sum_le_sum fun y _ => w424931 y).trans (le_of_eq ?_)
  have hsq : ∀ y, (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), b p) ^ 2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y),
        b p * ∑ q ∈ S ×ˢ S, if p.1 + p.2 = q.1 + q.2 then b q else 0 := fun y => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2, Finset.sum_filter]
    simp_rw [eq_comm (a := y)]
  simp_rw [hsq]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), Finset.sum_product]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  split_ifs
  · simp only [hb]
    ring
  · simp

end w115413

open w115413 in
theorem w259966 : w115413 := by
  intro K hK n m hm S a hS
  classical
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have w880922 : 0 < ε := by positivity
  have hsub : S ⊆ w141157 4 m := fun x hx => w760206 (hS x hx)
  set a' : (Fin 4 → ℤ) → ℂ := fun x => if x ∈ S then a x else 0 with ha'
  have w749115 : w271733 4 m a' = ∑ x ∈ S, ‖a x‖ ^ 2 := by
    unfold w271733
    rw [← Finset.sum_subset hsub fun x _ hx => by simp [ha', hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [ha', hx]
  have w697885 : ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
      (if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0) ≤ w075430 4 m a' := by
    unfold w075430 w876987
    refine le_trans (le_of_eq ?_) (w399621 hsub _ fun x₁ x₂ x₃ x₄ => ?_)
    · refine Finset.sum_congr rfl fun x₁ h₁ => Finset.sum_congr rfl fun x₂ h₂ =>
        Finset.sum_congr rfl fun x₃ h₃ => Finset.sum_congr rfl fun x₄ h₄ => ?_
      split_ifs <;> simp [ha', h₁, h₂, h₃, h₄]
    · split_ifs <;> positivity
  have hbound := hK ε w880922 m a' (by exact_mod_cast hm)
  rw [w749115] at hbound
  have hceil : K ε ≤ (⌈K ε⌉₊ : ℝ) := Nat.le_ceil _
  have w220781 : 0 ≤ (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2 := by positivity
  show _ ≤ (⌈K ε⌉₊ : ℝ) * (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2
  calc _ ≤ _ := w532291 S a
    _ ≤ w075430 4 m a' := w697885
    _ ≤ K ε * (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2 := hbound
    _ ≤ (⌈K ε⌉₊ : ℝ) * (m : ℝ) ^ ε * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil w220781

end w439130.w979832.w041480
