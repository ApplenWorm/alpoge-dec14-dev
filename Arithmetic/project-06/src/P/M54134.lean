module
public import P.M05035

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open Polynomial

theorem w097432 (s : ℕ) (χ : w658516 s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (w658516 s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q w795580 hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq w795580, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q w795580 hq hc
    set ι := algebraMap (w658516 s) (w384117 s)
    have w237745 : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, w795580]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have w338755 : IsIntegral (w658516 s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have w484762 : IsIntegral (w222586 s) z := isIntegral_trans z w338755
    let y₁ : w658516 s := ⟨z, w484762⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have w429525 : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), w795580, Polynomial.natDegree_X_sub_C]
      omega
    have w428092 : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, w428092] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ w429525 hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]

theorem w364708 : w567295 := fun s q χ c hq hc =>
  w097432 s χ c q.natDegree q rfl hq hc

end w439130.w966260.w930355
