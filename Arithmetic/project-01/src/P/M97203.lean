import P.M97223
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w341306

theorem w080348.w284116 {σ E ι : Type} [Field E] [Fintype ι] {p : ℕ} (ξ : Fin p → MvPolynomial σ E) (w : ι → MvPolynomial σ E)
    (h : ∀ v : Fin p → E, ∑ a, v a • ξ a ∈ Submodule.span E (Set.range w) → v = 0) : ∃ (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → Fin p → E), ∀ a,
      (∀ b, ∑ α ∈ S, (ξ b).coeff α * c α a = if a = b then 1 else 0) ∧ ∀ q, ∑ α ∈ S, (w q).coeff α * c α a = 0 := by
  classical
  obtain ⟨g, hg⟩ := ((Submodule.span E (Set.range w)).mkQ.comp (Fintype.linearCombination E ξ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => h v ((Submodule.Quotient.mk_eq_zero _).1 z))
  obtain ⟨Λ, h1, h2⟩ : ∃ Λ : MvPolynomial σ E →ₗ[E] Fin p → E, (∀ b, Λ (ξ b) = Pi.single b 1) ∧ ∀ q, Λ (w q) = 0 :=
    ⟨g.comp (Submodule.span E (Set.range w)).mkQ, fun b => by simpa using LinearMap.congr_fun hg (Pi.single b 1), fun q => by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Set.mem_range_self q)), map_zero]⟩
  have e : ∀ (S : Finset (σ →₀ ℕ)) (P : MvPolynomial σ E) a, P.support ⊆ S → ∑ α ∈ S, P.coeff α * Λ (monomial α 1) a = Λ P a := fun S P a s => by
    refine (Finset.sum_subset s fun α _ n => mul_eq_zero_of_left (notMem_support_iff.1 n) _).symm.trans ?_
    conv_rhs => rw [P.as_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have : (monomial α (P.coeff α) : MvPolynomial σ E) = P.coeff α • monomial α 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    exact (congrFun (map_smul Λ (P.coeff α) (monomial α 1)) a).symm.trans (congrArg (Λ · a) this.symm)
  refine ⟨Finset.univ.biUnion fun q => (Sum.elim ξ w q).support, fun α => Λ (monomial α 1), fun a => ⟨fun b => ?_, fun q => ?_⟩⟩
  · exact (e _ (ξ b) a (Finset.subset_biUnion_of_mem (fun q => (Sum.elim ξ w q).support) (Finset.mem_univ (.inl b)))).trans (by rw [h1, Pi.single_apply])
  · exact (e _ (w q) a (Finset.subset_biUnion_of_mem (fun q => (Sum.elim ξ w q).support) (Finset.mem_univ (.inr q)))).trans (congrFun (h2 q) a)

theorem w945627 : w629461 → w711768 → w923689 := by
  intro el w582664 n d p k E _ _ _ _ F₀ w545084 d0 hom w942729 ind
  obtain ⟨e⟩ := el n d
  have : CharZero k := RingHom.charZero (algebraMap k ℂ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨l, hl⟩ := e.ne E F₀ (Nat.cast_ne_zero.2 d0.ne') hom w942729
  obtain ⟨S, c, hc⟩ := w080348.w284116 w545084 (fun q : Fin n × Fin n => X q.1 * pderiv q.2 F₀) fun v m => by
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 m
    refine ind v (Matrix.of fun i j => y (j, i)) ?_
    rw [← hy, Fintype.sum_prod_type_right]
    simp only [v089970, C_mul', Matrix.of_apply]
  refine ⟨insert (val F₀ (e.φ l))⁻¹ (Set.range fun q : S × Fin p => c q.1 q.2), (Set.finite_range _).insert _, fun A F ξ hT hF hξ => ⟨fun K _ ψ x _ z => ?_, fun φ v m => ?_⟩⟩
  · subst hF
    have u : val F (e.φ l) * ⟨_, hT (Set.mem_insert _ _)⟩ = 1 := Subtype.ext
      (show (A.val : A →+* E) (val F (e.φ l)) * (val (map (A.val : A →+* E) F) (e.φ l))⁻¹ = 1 by
        rw [← ((w582664 n A F).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (e.φ l), mul_inv_cancel₀ hl])
    have h := fun i => congrArg (eval₂ ψ x) (e.cert A F (hom.of_map Subtype.val_injective) l i)
    simp only [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X, z, mul_zero, Finset.sum_const_zero] at h
    exact _root_.funext fun i => eq_zero_of_pow_eq_zero ((mul_eq_zero.1 (h i)).resolve_left (left_ne_zero_of_mul_eq_one ((map_mul ψ _ _).symm.trans ((congrArg ψ u).trans (map_one ψ)))))
  · choose c' h' using fun q : S × Fin p => show ∃ a : A, (a : E) = c q.1 q.2 from ⟨⟨_, hT (Set.mem_insert_of_mem _ ⟨q, rfl⟩)⟩, rfl⟩
    refine _root_.funext fun a => ?_
    obtain ⟨μ, hμ⟩ : ∃ μ : w704041 n →ₗ[ℂ] ℂ, ∀ (P : MvPolynomial (Fin n) A) (r : A), ∑ α ∈ S, (map (A.val : A →+* E) P).coeff α * c α a = r →
        μ (map (φ : A →+* ℂ) P) = φ r := ⟨∑ α : S, φ (c' (α, a)) • lcoeff ℂ α.1, fun P r t => by
      have : r = ∑ α : S, c' (α, a) * P.coeff α := Subtype.ext (by
        rw [← t, ← Finset.sum_coe_sort S]
        exact (Finset.sum_congr rfl fun α _ => (mul_comm _ _).trans (congrArg₂ (· * ·) (h' (α, a)).symm (coeff_map _ _ _))).trans
          (map_sum A.val (fun α : S => c' (α, a) * P.coeff α) _).symm)
      rw [this, map_sum φ, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun α _ => (congrArg (φ (c' (α, a)) * ·) (coeff_map (φ : A →+* ℂ) P α)).trans (map_mul φ _ _).symm⟩
    have z := (Submodule.span_le (p := LinearMap.ker μ)).2 (by
      rintro _ ⟨q, rfl⟩
      have := hμ (X q.1 * pderiv q.2 F) 0 (by rw [map_mul, map_X, ← pderiv_map, hF]; exact (hc a).2 q)
      rw [map_mul, map_X, ← pderiv_map, map_zero] at this
      exact this) m
    have t : ∀ b, μ (v b • map (φ : A →+* ℂ) (ξ b)) = if a = b then v b else 0 := fun b => by
      rw [map_smul, hμ (ξ b) (if a = b then 1 else 0) (by rw [hξ, (hc a).1 b]; split_ifs <;> rfl)]
      split_ifs <;> simp
    rw [LinearMap.mem_ker, map_sum, Finset.sum_congr rfl fun b _ => t b] at z
    simpa using z

end w341306
