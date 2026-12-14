import P.M82585

noncomputable section

namespace w439130.v861911.v006515

open MvPolynomial Module

namespace w379594

def w084059 (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (w111896 q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem w206096 {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ w111896 q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem w667957 {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (w477261 : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (w084059 F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (w111896 q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, w477261 _ (isHomogeneous_monomial _ (w206096 ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (w111896 q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with w107972 hsub hsub
  · rfl
  · exact absurd (Subtype.ext w107972.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm w107972
  · rfl

end w379594

open w379594 in
theorem w677580 : w379594 := by
  intro F _ q D β e _ w477261
  obtain ⟨κ, a, -, w217862, hli⟩ := exists_linearIndependent' F (w084059 F q D ∘ e)
  have htop : Submodule.span F (Set.range ((w084059 F q D ∘ e) ∘ a)) = ⊤ :=
    w217862.trans (w667957 e w477261)
  let σ := (Pi.basisFun F (w111896 q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : w111896 q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end w439130.v861911.v006515
