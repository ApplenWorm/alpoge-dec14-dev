module
public import P.M05035

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open Polynomial

theorem w318203 {R L F : Type} [CommRing R] [IsDomain R] [Field L] [IsAlgClosed L]
    [Algebra R L] [Field F] (hinj : Function.Injective (algebraMap R L))
    (hint : ∀ z : L, IsIntegral R z → ∃ y : R, algebraMap R L y = z) (χ : R →+* F) :
    ∀ (n : ℕ) (q : R[X]) (c : Fin n → F), q.Monic → q.map χ = ∏ i, (X - C (c i)) →
      ∃ y : Fin n → R, q = ∏ i, (X - C (y i)) ∧ ∀ i, χ (y i) = c i := by
  intro n
  induction n with
  | zero =>
    intro q c hq h
    refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
    rw [Fin.prod_univ_zero] at h ⊢
    have h0 : q.natDegree = 0 := by rw [← hq.natDegree_map χ, h, natDegree_one]
    have hc : q.coeff 0 = 1 := by rw [← h0]; exact hq
    rw [eq_C_of_natDegree_eq_zero h0, hc, C_1]
  | succ n ih =>
    intro q c hq h
    have w795580 : q.natDegree = n + 1 := by
      rw [← hq.natDegree_map χ, h, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i)]
      simp [natDegree_X_sub_C]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap R L)) (by
      rw [degree_eq_natDegree (hq.map _).ne_zero, hq.natDegree_map, w795580]
      exact_mod_cast Nat.succ_ne_zero n)
    have hzi : IsIntegral R z := ⟨q, hq, by have := hz.eq_zero; rwa [eval_map] at this⟩
    obtain ⟨y₀, rfl⟩ := hint z hzi
    have w432456 : q.IsRoot y₀ := by
      have := hz.eq_zero
      rw [eval_map, eval₂_at_apply] at this
      exact (map_eq_zero_iff _ hinj).1 this
    have hfac : (X - C y₀) * (q /ₘ (X - C y₀)) = q := mul_divByMonic_eq_iff_isRoot.2 w432456
    have hq₁ : (q /ₘ (X - C y₀)).Monic := (monic_X_sub_C y₀).of_mul_monic_left (by rw [hfac]; exact hq)
    have w000881 : (q.map χ).eval (χ y₀) = 0 := by rw [eval_map, eval₂_at_apply, w432456.eq_zero, map_zero]
    rw [h, eval_prod] at w000881
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.1 w000881
    simp only [eval_sub, eval_X, eval_C] at hj
    have hcj : χ y₀ = c j := sub_eq_zero.1 hj
    have h₁ : (q /ₘ (X - C y₀)).map χ = ∏ i : Fin n, (X - C (c (j.succAbove i))) := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero (c j)) ?_
      rw [← Fin.prod_univ_succAbove (fun i => X - C (c i)) j, ← h]
      conv_rhs => rw [← hfac]
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hcj]
    obtain ⟨y', hy', hχ'⟩ := ih _ _ hq₁ h₁
    refine ⟨Fin.insertNth j y₀ y', ?_, fun i => ?_⟩
    · rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      rw [← hy', hfac]
    · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · rw [Fin.insertNth_apply_same, hcj]
      · rw [Fin.insertNth_apply_succAbove, hχ']

end w439130.w966260.w930355

theorem w439130.w966260.w930355.w915796 : w439130.w966260.w930355.w482196 := by
  intro s n q χ c hq h
  refine w439130.w966260.w930355.w318203 (L := w439130.w966260.w930355.w384117 s) (fun a b hab => Subtype.ext hab)
    (fun z hz => ?_) χ n q c hq h
  exact ⟨⟨z, isIntegral_trans z hz⟩, rfl⟩
