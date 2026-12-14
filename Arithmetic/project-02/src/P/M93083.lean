import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704
open scoped Classical

namespace w059050

variable {F : Type} [Field F] [NumberField F]

abbrev v129527 (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem v815630 (l : FinitePlace F) (a : v129527 l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance w630540 (l : FinitePlace F) : IsDiscreteValuationRing (v129527 l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (v129527 l)

end w059050

theorem w059050 : w704903 := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, w573381⟩ := hA
  have hO : ∀ a : w059050.v129527 l, v (up (a : F)) ≤ 1 := fun a => by
    rw [w573381]; exact Real.rpow_le_one (by positivity) (w059050.v815630 l a) ht.le
  have : Module.IsTorsionFree (w059050.v129527 l) w687479 := .trans_faithfulSMul (w059050.v129527 l) F w687479
  let M : Submodule (w059050.v129527 l) w687479 := Submodule.span (w059050.v129527 l) (Set.range x)
  have : Module.Finite (w059050.v129527 l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := w059050.v129527 l) (M := M)
  have w239453 : ∀ (a : w059050.v129527 l) (y : w687479), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [w239453, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : w687479),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (w059050.v129527 l) (fun j => (b j : w687479)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (w059050.v129527 l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => w059050.v815630 l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : w687479))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w239453, mul_comm]

end w439130.w893729.v010040
