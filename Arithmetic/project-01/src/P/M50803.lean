import P.M19154
import P.M54753

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField w740347.w196953.J Set

theorem w091098 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {z : σ → K}
    (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : w707046 D z = 1 := by
  have e : (Matrix.of fun a b => D a (z b)) = 1 := Matrix.ext fun a b => (h a b).trans Matrix.one_apply.symm
  unfold w707046
  rw [e, Matrix.det_one]

theorem w923894 (w676138 : w803620.w846000) {k Ω R L L' τ κ I I' : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Field L']
    [Algebra k Ω] [Algebra Ω R] [Algebra Ω L] [Algebra Ω L'] [Algebra k L] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] L} {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (fg : v021549 k L) (tb : IsTranscendenceBasis k (Z t y ι)) {m c l : ℕ} {b : Fin l → Ω} {g : L}
    (h : w767388 k t y ι m c b g) : w767388 k t y ι' m c b (α g) := by
  intro D' hD' O hO
  obtain ⟨D, hD, -⟩ := (w676138 k L fg _ _ tb).1
  have := hD.v709014
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, w707046 D' (fun a => α (u (ε.symm a))) = α (w707046 D u) := by
    intro u
    have e1 : w707046 (D' ∘ ε) (α.restrictScalars k ∘ u) = w707046 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : w707046 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := w091098 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, w375084 (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  have ex : ∃ (u : τ ⊕ I × κ → L) (β a : L), (∀ i, α (u i) ∈ O) ∧ β ∈ insert 1 (range (algebraMap Ω L ∘ b)) ∧ α a ∈ O ∧
      a * (β ^ c * w707046 D u ^ m) = g := by
    rcases w271831 O hO.1 (α : L →+* L') with o | o
    · exact ⟨Z t y ι, 1, g, fun i => o _, mem_insert _ _, o _, by rw [w091098 hD.dual, one_pow, one_pow, mul_one, mul_one]⟩
    · obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
        show α.restrictScalars k (algebraMap k L a) ∈ O
        rw [AlgHom.commutes]
        exact hO.2 a⟩
      obtain ⟨β, m, -, eβ⟩ := w549013 (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
      beta_reduce at l
      rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
      obtain ⟨a, w986238⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
      exact ⟨u, β, a, hu, m, a.2, w986238⟩
  obtain ⟨u, β, a, hu, hβ, ha, rfl⟩ := ex
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact w017923 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (w647261 (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end w803620.w695254
