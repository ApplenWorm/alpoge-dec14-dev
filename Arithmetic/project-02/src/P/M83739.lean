module
public import P.M32709

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

section w590459

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [w523590 k F] in
private theorem w863134 {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : w964422 p y h = c := by
  unfold w964422
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [w523590 k F] in
private theorem w156968 {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem w782097 {x : F} (hx : w903725 k x) [w523590 k k⟮x⟯] (w : k⟮x⟯)
    (hwK : w903725 k w) (w631577 : w903725 k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (w413698 p (w : F) h) = w413698 p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := w892709 p w631577 h
  have hcx : w964422 p (w : F) h = c :=
    w863134 p (w892709 p w631577 h) hc
  have w592256 : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p, Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, w156968, mul_comm]
  have hu := w892709 p hwK (Algebra.trace k⟮x⟯ F h)
  unfold w413698
  rw [w863134 p hu w592256, hcx]

end w590459

end w655421
