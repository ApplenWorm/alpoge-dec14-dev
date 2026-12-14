import Mathlib

set_option autoImplicit false
namespace w258468.w149684
open IntermediateField
theorem size : ∃ δ : ℕ → ℕ, Computable δ ∧ ∀ σ n m, n ≤ σ → 1 ≤ m → m ≤ σ → (n + 1) * (σ * ((n + 1) * m) ^ n) ≤ δ σ ∧ σ + 1 ≤ δ σ := by
  have a := Primrec.nat_mul.comp Primrec.succ (Primrec.nat_mul.comp Primrec.id ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_mul.comp Primrec.succ Primrec.id) Primrec.id))
  refine ⟨fun σ => (σ + 1) * (σ * ((σ + 1) * σ) ^ σ) + (σ + 1), (Primrec.nat_add.comp a Primrec.succ).to_comp, fun σ n m x y z => ⟨le_add_right ?_, Nat.le_add_left _ _⟩⟩
  exact Nat.mul_le_mul (Nat.succ_le_succ x) (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.succ_le_succ x) z) n).trans
    (Nat.pow_le_pow_right (Nat.mul_pos σ.succ_pos (y.trans z)) x)))
theorem v122109 {G δ : ℕ → ℕ} (g : Computable G) (d : Computable δ) : Computable fun σ => 1 + G (δ σ) := Primrec.nat_add.to_comp.comp (.const 1) (g.comp d)
theorem w585816 {k : Type} [Field k] [CharZero k] (E : IntermediateField ℚ k) : ∃ K : IntermediateField (adjoin ℚ (∅ : Set k)) k,
    Module.rank (adjoin ℚ (∅ : Set k)) K = Module.rank ℚ E ∧ ∀ a ∈ E, a ∈ K := by
  rw [adjoin_empty]
  exact ⟨extendScalars bot_le, (relrank_eq_rank_of_le bot_le).symm.trans (relrank_bot_left E), fun _ m => m⟩
theorem v704198 {K R ι : Type} [Field K] [Field R] [Algebra K R] [Finite ι] {ψ : ι → R} (h : adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤) : (⊤ : IntermediateField K R).FG ∧
    adjoin K {a | ∃ g g', g ∈ Submodule.span K (Set.range ψ) ∧ g' ∈ Submodule.span K (Set.range ψ) ∧ a = g / g'} = ⊤ :=
  ⟨h ▸ fg_adjoin_of_finite ((Set.finite_range fun p : ι × ι => ψ p.1 / ψ p.2).subset fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩),
    top_le_iff.1 (h.ge.trans (adjoin.mono _ _ _ fun _ ⟨i, j, e⟩ => ⟨_, _, Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨j, rfl⟩, e⟩))⟩
theorem v042171 {K F R L ι : Type} [Field K] [Field F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] [Finite ι]
    (j : R →ₐ[K] L) {z : ι → R} (h : IsTranscendenceBasis K z) (e : Algebra.trdeg F L = Algebra.trdeg K R) : IsTranscendenceBasis F (j ∘ z) :=
  ((h.1.map' j.injective).extendScalars F).isTranscendenceBasis_of_trdeg_le_of_finite (e.trans h.cardinalMk_eq_trdeg.symm).le
end w258468.w149684
