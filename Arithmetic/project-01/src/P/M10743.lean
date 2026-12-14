module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w293026
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328

private theorem w525032 {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem w662616 (hPL : w110534) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : w877358 F → B) (N : ℕ+)
    (ℓ : w877358 F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - w625083 w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ w449595 j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : w877358 F → ℝ := fun w => Real.log (w.norm (j (c w))) - w625083 w (u (c w))
  let w488775 : w877358 F → ℝ := fun w => Real.log (w.bound N)
  have w052411 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, w625083, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have w351976 : w488775.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [w488775, w877358.bound, h1])
  have hframe : ∑ᶠ w, A w = w449595 j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [w525032 A w052411, finsum_eq_sum_of_fintype]
    unfold w449595
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : w625083 (.inl v : w877358 F) x = 0 := by
        unfold w625083
        split <;> rfl
      simp [A, hc, w877358.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + w488775 w) :=
        finsum_le_finsum hℓ ((w052411.union w351976).subset (Function.support_add A w488775)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, w488775 w := finsum_add_distrib w052411 w351976
    _ = _ := by rw [hframe, hsum N]

end w439130.v875870.w293026
