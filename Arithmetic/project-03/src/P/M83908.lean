module

public import P.M67531

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

abbrev w184902 (s : w911996 w656522 ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem w971833 {M : ℝ} (w646646 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, w307725 s τ r i) → ∑ i ∈ U, ∏ k, w184902 s (r k) (i k) ≤ M)
    (a : Fin n → w152394 ρ κ I j) (W : Finset (w992292 E → Fin n → w152394 ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(w136502 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, w136502 s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, w713276⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := w401990 w713276
  let U : Finset (Fin n → κ) := {i | w307725 s τ r i}
  have hU (i) (hi : i ∈ U) : w307725 s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(w136502 s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => v493246 s E r i ω, |(w136502 s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := w401990 (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := w578343 ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, w184902 s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (w580724 (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).w324283, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem w324015 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), w307725 s τ r₀ i₀ ∧ ∀ (a : Fin n → w152394 ρ κ I j)
      (W : Finset (w992292 E → Fin n → w152394 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(w136502 s I E j n τ x : ℝ)| ≤
        Real.exp (w426797 (w184902 s) n (w802733 r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := w561592 h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => w307725 s τ p.1 p.2)
    (fun p => w426797 (w184902 s) n (w802733 p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, w971833 (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine w585011 r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (w763557 (w184902 s) hn r (w802733 r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end w357961.v174784.w693706
