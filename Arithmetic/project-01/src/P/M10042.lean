import Mathlib
set_option autoImplicit false

namespace w675311.w840377
open Set
variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem w348245 {s : Set L} (h : IntermediateField.adjoin E s = ⊤) : IsFractionRing (Algebra.adjoin E s) L := IsFractionRing.of_field _ _ fun y => by
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (h.ge (IntermediateField.mem_top (x := y)))
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem w667821 {ι : Type} {z : ι → L} {o b : ι} (h : IntermediateField.adjoin E (range z) = ⊤) (z0 : z o = 1) (n : z b ≠ 0) :
    IsFractionRing (Algebra.adjoin E (range fun i => z i / z b)) L := by
  refine w348245 (top_le_iff.1 (h.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_))))
  have m : ∀ j, z j / z b ∈ IntermediateField.adjoin E (range fun i => z i / z b) := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have q := div_mem (m i) (m o)
  rwa [div_div_div_cancel_right₀ n, z0, div_one] at q

theorem v469795 (fg : (⊤ : IntermediateField E L).FG) : ∃ (n : ℕ) (τ : Fin n → L), IsTranscendenceBasis E τ := by
  obtain ⟨s, hs⟩ := fg
  have := w348245 hs
  have := IsLocalization.isAlgebraic L (nonZeroDivisors (Algebra.adjoin E (s : Set L)))
  obtain ⟨t, ht, b⟩ := exists_isTranscendenceBasis_subset (R := E) (s : Set L)
  have : Finite t := s.finite_toSet.subset ht
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  exact ⟨n, _, (isTranscendenceBasis_equiv e.symm).2 b⟩

theorem w228768 {N r : ℕ} (x : Fin r → Fin N → L) (fg : (⊤ : IntermediateField E L).FG) (hx : ∀ i, x i ≠ 0) : ∃ (M : ℕ) (w : Fin (M + 1) → L), w 0 = 1 ∧ (∀ b, w b ≠ 0) ∧
    IntermediateField.adjoin E (range w) = ⊤ ∧ ∀ b i, ∃ l, x i l ≠ 0 ∧ ∀ j, x i j / x i l ∈ Algebra.adjoin E (range fun c => w c / w b) := by
  classical
  obtain ⟨s, hs⟩ := fg
  choose l₀ h₀ using fun i => Function.ne_iff.1 (hx i)
  have nz : ∀ l : {l : Fin r → Fin N // ∀ i, x i (l i) ≠ 0}, ∏ i, x i (l.1 i) ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun i _ => l.2 i
  have c0 : ∏ i, x i (l₀ i) ≠ 0 := nz ⟨l₀, h₀⟩
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (↥((insert 1 s).erase 0) × {l : Fin r → Fin N // ∀ i, x i (l i) ≠ 0})
  obtain ⟨σ, w118748, w592866⟩ : ∃ σ : Fin (M + 1) → ↥((insert 1 s).erase 0) × {l : Fin r → Fin N // ∀ i, x i (l i) ≠ 0},
      σ 0 = (⟨1, Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_insert_self _ _⟩⟩, ⟨l₀, h₀⟩) ∧ Function.Surjective σ :=
    ⟨Fin.cons _ e.symm, rfl, fun q => ⟨(e q).succ, e.symm_apply_apply q⟩⟩
  have w040275 : ∀ b, ((σ b).1 : L) ≠ 0 := fun b => (Finset.mem_erase.1 (σ b).1.2).1
  refine ⟨M, fun c => (σ c).1 * ((∏ i, x i ((σ c).2.1 i)) / ∏ i, x i (l₀ i)), by simp only [w118748, one_mul, div_self c0], fun b => mul_ne_zero (w040275 b) (div_ne_zero (nz _) c0),
    top_le_iff.1 (hs.ge.trans (IntermediateField.adjoin_le_iff.2 fun y hy => ?_)), fun b i => ⟨_, (σ b).2.2 i, fun j => ?_⟩⟩
  · rcases eq_or_ne y 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨c, hc⟩ := w592866 (⟨y, Finset.mem_erase.2 ⟨n, Finset.mem_insert_of_mem hy⟩⟩, ⟨l₀, h₀⟩)
      exact IntermediateField.subset_adjoin _ _ ⟨c, by simp only [hc, div_self c0, mul_one]⟩
  · rcases eq_or_ne (x i j) 0 with n | n
    · rw [n, zero_div]
      exact zero_mem _
    obtain ⟨c, hc⟩ := w592866 ((σ b).1, ⟨Function.update (σ b).2.1 i j, fun i' => by
      rcases eq_or_ne i' i with rfl | o
      · rwa [Function.update_self]
      · rw [Function.update_of_ne o]
        exact (σ b).2.2 i'⟩)
    refine Algebra.subset_adjoin ⟨c, ?_⟩
    simp only [hc]
    rw [mul_div_mul_left _ _ (w040275 b), div_div_div_cancel_right₀ c0, div_eq_div_iff (nz _) ((σ b).2.2 i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun i' => x i' ((σ b).2.1 i')) (Finset.mem_univ i), Function.update_self,
      Finset.prod_congr rfl fun i' o => congrArg (x i') (Function.update_of_ne (Finset.ne_of_mem_erase o) j (σ b).2.1)]
    ring

end w675311.w840377
