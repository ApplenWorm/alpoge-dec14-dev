import Mathlib

set_option autoImplicit false
set_option linter.all false
namespace w258468.w795754.V
open IntermediateField Set

variable {k K κ : Type} [Field k] [Field K] [Algebra k K]

theorem w083519 [CharZero k] (fg : (⊤ : IntermediateField k K).FG) {y : κ → K} (tb : IsTranscendenceBasis k y)
    (V : Submodule k K) (hV : adjoin k (V : Set K) = ⊤) :
    ∃ z : Option κ → K, (∀ i, z i ∈ V) ∧ IsTranscendenceBasis k (z ∘ some) ∧ adjoin k (range z) = ⊤ := by
  have a1 : Algebra.IsAlgebraic (adjoin k (V : Set K)) K :=
    ⟨fun x => isAlgebraic_algebraMap (⟨x, hV ▸ mem_top⟩ : adjoin k (V : Set K))⟩
  have a2 : Algebra.IsAlgebraic (Algebra.adjoin k (V : Set K)) K := isAlgebraic_adjoin_iff_top.1 a1
  obtain ⟨S, hS, w014643⟩ := exists_isTranscendenceBasis_subset (R := k) (V : Set K)
  obtain ⟨e⟩ := Cardinal.eq.1 (tb.cardinalMk_eq w014643)
  obtain ⟨x, w370229, hx⟩ : ∃ x : κ → K, IsTranscendenceBasis k x ∧ ∀ i, x i ∈ V :=
    ⟨_, w014643.comp_equiv e, fun i => hS (e i).2⟩
  have a3 := w370229.isAlgebraic_field
  have w560602 : Algebra.EssFiniteType k K := fg_top_iff.1 fg
  have w531508 : Algebra.EssFiniteType (adjoin k (range x)) K := Algebra.EssFiniteType.of_comp k _ _
  have w142267 : FiniteDimensional (adjoin k (range x)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have a7 : CharZero (adjoin k (range x)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have w955566 : Finite (IntermediateField (adjoin k (range x)) K) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element _ _)
  obtain ⟨θ, hθ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun E : {E : IntermediateField (adjoin k (range x)) K // E ≠ ⊤} =>
      (Subalgebra.toSubmodule (E.1.restrictScalars k).toSubalgebra).comap V.subtype) fun E hE => E.2 (by
      have h1 : adjoin k (V : Set K) ≤ E.1.restrictScalars k := adjoin_le_iff.2 fun v w573381 => by
        have : (⟨v, w573381⟩ : V) ∈ (Subalgebra.toSubmodule (E.1.restrictScalars k).toSubalgebra).comap V.subtype :=
          hE ▸ Submodule.mem_top
        exact this
      exact eq_top_iff.2 fun v _ => h1 (hV ▸ mem_top))
  have h2 : adjoin (adjoin k (range x)) {θ.1} = ⊤ := by
    by_contra h
    exact hθ ⟨_, h⟩ (mem_adjoin_simple_self _ θ.1)
  refine ⟨fun o => o.elim θ.1 x, fun o => ?_, w370229, eq_top_iff.2 fun v _ => ?_⟩
  · cases o with
    | none => exact θ.2
    | some i => exact hx i
  · have h3 : v ∈ (adjoin (adjoin k (range x)) {θ.1}).restrictScalars k := by
      rw [h2]
      exact mem_top
    rw [adjoin_adjoin_left] at h3
    refine adjoin.mono _ _ _ ?_ h3
    rintro _ (⟨i, rfl⟩ | rfl)
    exacts [⟨some i, rfl⟩, ⟨none, rfl⟩]

theorem w546738 [CharZero k] (fg : (⊤ : IntermediateField k K).FG) {y : κ → K} (tb : IsTranscendenceBasis k y)
    (U : Submodule k K) (h : adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤)
    (h1 : Function.Surjective (algebraMap k K) → 1 ∈ U) : ∃ (g : K) (z : Option κ → K), g ≠ 0 ∧
      (∀ a ∈ insert 1 (range z), g * a ∈ U) ∧ IsTranscendenceBasis k (z ∘ some) ∧ adjoin k (range z) = ⊤ := by
  obtain ⟨g, hg, w586492⟩ : ∃ g ∈ U, g ≠ 0 := by
    by_contra! n
    refine one_ne_zero (n 1 (h1 fun v => mem_bot.1 ?_))
    refine adjoin_le_iff.2 ?_ (h ▸ mem_top : v ∈ adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'})
    rintro _ ⟨a, ha, b, -, rfl⟩
    rw [n a ha, zero_div]
    exact zero_mem _
  have m : ∀ a ∈ U, a / g ∈ adjoin k (U.comap (LinearMap.mulLeft k g) : Set K) := fun a ha =>
    subset_adjoin _ _ (show g * (a / g) ∈ U by rwa [mul_div_cancel₀ _ w586492])
  obtain ⟨z, hz, t, e⟩ := w083519 fg tb (U.comap (LinearMap.mulLeft k g)) (eq_top_iff.2 (h ▸ adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [← div_div_div_cancel_right₀ w586492]
    exact div_mem (m a ha) (m b hb))))
  refine ⟨g, z, w586492, ?_, t, e⟩
  rintro _ (rfl | ⟨i, rfl⟩)
  · rwa [mul_one]
  · exact hz i

theorem w448229 {r : ℕ} {ψ : Fin r → K} (li : LinearIndependent k ψ) {z : κ → K} (hz : adjoin k (range z) = ⊤) {h : K} (h0 : h ≠ 0)
    (h1 : h ∈ Submodule.span k (range ψ)) (h2 : ∀ i, h * z i ∈ Submodule.span k (range ψ)) :
    0 < r ∧ LinearIndependent k ψ ∧ adjoin k {a | ∃ i i', a = ψ i / ψ i'} = ⊤ := by
  have w575353 : 0 < r := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [range_eq_empty, Submodule.span_empty] at h1
    exact h0 h1)
  have m : ∀ x ∈ Submodule.span k (range ψ), x / ψ ⟨0, w575353⟩ ∈ adjoin k {a | ∃ i i', a = ψ i / ψ i'} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact subset_adjoin _ _ ⟨i, _, rfl⟩
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_div_assoc]; exact IntermediateField.smul_mem _ hx
  refine ⟨w575353, li, eq_top_iff.2 (hz ▸ adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨i, rfl⟩
  have := div_mem (m _ (h2 i)) (m _ h1)
  rwa [div_div_div_cancel_right₀ (li.ne_zero _), mul_div_cancel_left₀ _ h0] at this

theorem v952775 (d : ℕ) : (d + 2) ^ 2 * (2 ^ 2 ^ (d + 12) + 1) + 1 ≤ 2 ^ 2 ^ (d + 14) := by
  have h1 : d + 12 < 2 ^ 2 ^ (d + 12) := Nat.lt_two_pow_self.trans Nat.lt_two_pow_self
  have h2 : 2 ^ 2 ^ (d + 14) = (2 ^ 2 ^ (d + 12)) ^ 4 := by
    rw [← pow_mul, show d + 14 = d + 12 + 2 from rfl, pow_add 2 (d + 12) 2, show 2 ^ 2 = 4 from rfl]
  rw [h2]
  generalize 2 ^ 2 ^ (d + 12) = l at h1
  have h3 : (d + 2) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : l + 2 ≤ l ^ 2 := by nlinarith
  have h5 : 1 ≤ l ^ 2 := by omega
  calc (d + 2) ^ 2 * (l + 1) + 1 ≤ l ^ 2 * (l + 1) + l ^ 2 := add_le_add (Nat.mul_le_mul_right _ h3) h5
    _ = l ^ 2 * (l + 2) := by ring
    _ ≤ l ^ 2 * l ^ 2 := Nat.mul_le_mul_left _ h4
    _ = l ^ 4 := by ring

end w258468.w795754.V
