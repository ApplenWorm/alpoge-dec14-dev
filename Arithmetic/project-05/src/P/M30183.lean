import P.M07739
import P.M98535
import P.M15424

open w403962.v724242
namespace w595962.w325710

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (w507421 f)} {φ : w507421 f →+* w687479}

theorem w531576 {K : w158202} {z w : w687479} (S : Subalgebra ℚ w687479) (hK : ∀ a ∈ K,
    a ∈ S) (hz : z ∈ S)
    (hw : w ∈ K ⊔ IntermediateField.adjoin ℚ {z}) : w ∈ S := by
  have alg : S.IsAlgebraic := fun a _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have le : K ⊔ IntermediateField.adjoin ℚ {z} ≤ alg.toIntermediateField :=
    sup_le (fun a ha => hK a ha) (IntermediateField.adjoin_simple_le_iff.2 hz)
  exact le hw

theorem w502414 {K : w158202} (β : Module.Basis (Fin n) ℚ K) (S : Subalgebra ℚ w687479)
    (hβ : ∀ i, (β i : w687479) ∈ S)
    (a : w687479) (ha : a ∈ K) : a ∈ S := by
  have e := congrArg K.val (β.sum_repr ⟨a, ha⟩)
  rw [map_sum] at e
  refine (show _ = a from e) ▸ S.sum_mem fun i _ => ?_
  rw [map_rat_smul]
  exact S.smul_mem (hβ i) _

theorem w865033 {p : ℕ} [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) {a : w687479}
    (ha : IsIntegral ℤ a) : ‖ι a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral
    ((ha.map ι.toIntAlgHom).tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem w200862.w687712 (h : w200862 Z φ) {p : ℕ} [Fact p.Prime]
    (ι : w687479 →+* PadicAlgCl p)
    (γ : RingAut w687479) {t : w507421 f} (ht : IsIntegral ℤ (φ t)) (hm : 1 ≤ ‖ι (γ (φ t) - φ t)‖) :
    ∃ v, 1 ≤ ‖ι (γ (φ (w853171 Z v)) - φ (w853171 Z v))‖ := by
  by_contra! c
  refine absurd hm (not_le.2 ?_)
  clear hm
  have ht' := h.v844292.1 ht
  clear ht
  induction ht' using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨v, rfl⟩ := m
    exact c v
  | zero => simp
  | add a b _ _ u v =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
  | neg a _ u => rwa [map_neg, map_neg, ← neg_sub', map_neg, norm_neg]

theorem w200862.w586903 (h : w200862 Z φ) {K : w158202} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → w507421 f} (hκ : ∀ i, φ (κ i) = β i) {δ x y : w507421 f} (δ₀ : δ ≠ 0)
      (int : IsIntegral ℤ (φ δ)) :
    w833040 Z κ δ x y ↔ w655541 K (φ δ) (φ x / φ y) := by
  have hw : Function.Injective fun v : Fin (s + 1) → Fin (v796865 f + 1) =>
      (finFunctionFinEquiv v : ℕ) := Fin.val_injective.comp finFunctionFinEquiv.injective
  have key : ∀ (γ : RingAut w687479) (r : w507421 f), (∀ a, γ (φ a) = φ (v251235 r a)) →
      (v251235 r x * y = x * v251235 r y ↔ γ (φ x / φ y) = φ x / φ y) := by
    intro γ r e
    rw [← h.injective.eq_iff, map_mul, map_mul, ← e, ← e, map_div₀]
    by_cases y₀ : φ y = 0
    · simp [y₀]
    · exact (div_eq_div_iff ((map_ne_zero γ).2 y₀) y₀).symm
  refine ⟨fun H p _ ι γ unit fr => ?_, fun H r hr fix => ?_⟩
  · obtain ⟨r, hr, e⟩ := h.restrict γ.1
    rcases H r hr (fun i => h.injective (by rw [← e, hκ]; exact γ.2 _ (β i).2)) with u | u
    · exact (key γ.1 r e).1 u
    · obtain ⟨_, ⟨v, rfl⟩, -, le⟩ := (h.w562694 hw δ₀ int).1 u p ι unit
      have := fr _ (w865033 ι
        (h.v844292.2 (AddSubgroup.subset_closure ⟨v, rfl⟩)))
      beta_reduce at le
      rw [map_one, map_one, norm_one, map_sub, ← e] at le
      rw [pow_one] at this
      exact absurd le (not_le.2 this)
  obtain ⟨γ, e⟩ := (h.extend r hr).2
  by_cases ne : γ (φ x / φ y) = φ x / φ y
  · exact .inl ((key γ r e).2 ne)
  refine .inr ((h.w562694 hw δ₀ int).2 fun p _ ι unit => ?_)
  let E : RingAut w687479 → Subalgebra ℚ w687479 := fun σ =>
    AlgHom.equalizer (σ : w687479 →+* w687479).toRatAlgHom (AlgHom.id ℚ w687479)
  have hγ : γ ∈ w115993 K := w502414 β (E γ) fun i => show γ (β i : w687479) = β i by
    rw [← hκ, e, fix]
  have alg : IsIntegral ℚ (φ x / φ y) := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).isIntegral
  have := IntermediateField.adjoin.finiteDimensional alg
  let L : w158202 := K ⊔ IntermediateField.adjoin ℚ {φ x / φ y}
  have : NumberField L := NumberField.mk
  obtain ⟨i, hi⟩ := w983457 (K := K) (L := L) (ι := ι) le_sup_left
    (fun σ fr _ hz => w531576 (E σ.1) σ.2 (H p ι σ unit fr) hz)
    (NumberField.RingOfIntegers.basis L) (γ := ⟨γ, hγ⟩)
    ((le_sup_right : _ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ _)) ne
  have ratio : φ x / φ y ∈ φ.toRatAlgHom.range := by
    rw [div_eq_mul_inv]
    exact mul_mem ⟨x, rfl⟩ (φ.toRatAlgHom.range.inv_mem_of_algebraic (x := ⟨φ y, y, rfl⟩)
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _))
  obtain ⟨t, ht⟩ := w531576 φ.toRatAlgHom.range
    (w502414 β _ fun i => ⟨κ i, hκ i⟩) ratio (NumberField.RingOfIntegers.basis L i : L).2
  replace ht : φ t = _ := ht
  obtain ⟨v, w573381⟩ := h.w687712 ι γ (t := t)
    (ht ▸ (NumberField.RingOfIntegers.basis L i).isIntegral_coe.map L.val.toRingHom.toIntAlgHom)
      (ht ▸ hi)
  rw [e, ← map_sub] at w573381
  refine ⟨_, ⟨v, rfl⟩, fun z₀ => ?_, by simpa only [map_one, norm_one] using w573381⟩
  beta_reduce at z₀
  rw [z₀, map_zero, norm_zero] at w573381
  exact absurd w573381 (by norm_num)

end w595962.w325710
