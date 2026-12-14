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
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, w307725 s τ r i) →
      ∑ i ∈ U, ∏ k, w184902 s (r k) (i k) ≤ M)
    (a : Fin n → w152394 ρ κ I j) (W : Finset (w992292 E → Fin n → w152394 ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(w136502 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, w136502 s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := w401990 h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (w307725 s τ r)).image (v493246 s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, w713276⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := w401990 (Rat.cast_ne_zero.1 (abs_ne_zero.1 w713276))
      obtain ⟨rfl, rfl⟩ := w578343 ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (w580724 (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.w324283]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact w646646

theorem w324015 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), w307725 s τ r₀ i₀ ∧ ∀ (a : Fin n → w152394 ρ κ I j)
      (W : Finset (w992292 E → Fin n → w152394 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(w136502 s I E j n τ x : ℝ)| ≤
        Real.exp (w426797 (w184902 s) n (w802733 r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := w561592 h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => w307725 s τ p.1 p.2).exists_max_image
      (fun p => w426797 (w184902 s) n (w802733 p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    w971833 (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (w585011 r U (fun i => ∏ k, w184902 s (r k) (i k))
    (Real.exp_nonneg (w426797 (w184902 s) n (w802733 r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (w763557 (w184902 s) hn r (w802733 r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (w426797 _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end w357961.v174784.w693706
