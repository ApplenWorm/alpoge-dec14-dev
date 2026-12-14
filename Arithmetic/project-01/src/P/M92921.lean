import P.M45289
import P.M13781

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 Set

namespace w675311.E

theorem w387758 : v119115 → w990209 → w236525 → w932838 → v215566 := by
  classical
  intro o _ w110838 tm N n d a b k J _ _ _ G hG M L _ _ ξ σ top h hσ μ κ
  by_cases inj : Function.Injective κ
  swap
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 inj
    rw [v015178, Matrix.det_zero_of_column_eq ne fun s => by rw [Matrix.of_apply, Matrix.of_apply, e], map_zero, zero_mul]
    exact zero_mem _
  have h' : ∀ f, aeval ξ f = 0 ↔ f ∈ v609327 (gen G) := h
  have x0 : ξ ≠ 0 := fun z => one_ne_zero ((map_one (aeval ξ : v288669 N k →ₐ[k] L)).symm.trans ((h 1).2 fun l => by
    obtain ⟨e, q⟩ := (h (X l)).1 (by rw [aeval_X, z]; rfl) l
    exact ⟨e + 1, by rwa [mul_one, pow_succ]⟩))
  obtain ⟨e, γ, -, can⟩ := M.canonical
  obtain ⟨w, -, w₁, w₂, -⟩ := can L (algebraMap k L) ξ x0 fun f m => (h' f).2 m
  have rk := w447294.v301926 o.w643805 o.derive top h' ⟨w₁, w₂⟩
  have le : n + 1 ≤ N := by simpa using w₁.fintype_card_le_finrank
  obtain ⟨l, l₁, l₂⟩ := w110838 N (n + 1) k (v609327 (gen G)) ((o.gen N k J G).2.1 (fun _ => d) hG).2.1 fun l _ => by
    by_contra q
    refine w447294.v616128 o.w643805 rk (fun i => aeval ξ (l i)) (algebraicIndependent_iff.2 fun R z => by_contra fun w669257 => q ⟨R, w669257, (h' _).1 ?_⟩)
    exact (comp_aeval_apply l (aeval ξ : v288669 N k →ₐ[k] L) R).trans z
  obtain ⟨p, u, u0, p0, hp⟩ := w447294.w482381 o hG (fun j => (h' _).2 ((o.sat N k _).1 (Ideal.subset_span ⟨j, rfl⟩))) l l₁
    (fun K _ φ x q => l₂ K φ x (((o.sat N k _).2.2.2.1 K φ x).1.2 q)) μ κ
  have := w447294.v532100 (Algebra.adjoin k (range ξ)).toSubmodule (p * Polynomial.C σ) u0 fun t q => by
    obtain ⟨η, H, e₁, e₂, e₃, e₄⟩ := hp t q
    have top' : IntermediateField.adjoin k (range η) = ⊤ := top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 fun y m =>
      IntermediateField.algebra_adjoin_le_adjoin k _ (e₁.ge (Algebra.subset_adjoin m))))
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← e₄, ← e₁]
    refine tm N _ k L η κ H σ top' e₂ (w447294.v255836 o.w643805 (fun y => ?_) ?_) e₃ (e₁.symm ▸ hσ)
    · have s : range (fun i : {i // i ∉ range κ} => η i) = η '' (range κ)ᶜ := (image_eq_range η _).symm
      rw [s]
      have m : IntermediateField.adjoin k (range η) ≤ (algebraicClosure (IntermediateField.adjoin k (η '' (range κ)ᶜ)) L).restrictScalars k :=
        IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun i => mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (e₃ i).isAlgebraic))
      exact mem_algebraicClosure_iff.1 (m (top'.ge trivial))
    · have c : Fintype.card {i // i ∈ range κ} = N - (n + 1) := (Fintype.card_congr (Equiv.ofInjective κ inj).symm).trans (Fintype.card_fin _)
      rw [rk, Fintype.card_subtype_compl, c, Fintype.card_fin]
      omega
  rwa [Polynomial.eval_mul, Polynomial.eval_C, p0] at this

end w675311.E
