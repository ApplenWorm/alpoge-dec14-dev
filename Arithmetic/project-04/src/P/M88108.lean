import P.M91589

noncomputable section

open Filter Set

namespace w439130.w705092.v746865

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w936872 {R : Subalgebra k K}
    (h : ∀ x : K, ∃ a ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = a) : IsFractionRing R K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun t => ?_, fun x => ?_, fun {u v} huv => ⟨1, ?_⟩⟩
  · refine isUnit_iff_ne_zero.2 fun h0 => nonZeroDivisors.coe_ne_zero t ?_
    exact Subtype.ext h0
  · obtain ⟨a, ha, s, hs, hs0, e⟩ := h x
    refine ⟨(⟨a, ha⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩), e⟩
  · rw [Subtype.ext huv]

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma w849060 {M : ℕ} (w : Fin M → K) (t : K) (i₀ : Fin M) (h1 : w i₀ = 1) (ht : t ≠ 0)
    (top : IntermediateField.adjoin k (range w) = ⊤) (x : K) :
    ∃ a ∈ w546738 k w t, ∃ s ∈ w546738 k w t, s ≠ 0 ∧ x * s = a := by
  set S : Set K := range fun i => w i / t
  have hS : IntermediateField.adjoin k S = ⊤ := by
    rw [eq_top_iff, ← top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : w i = (w i / t) / (w i₀ / t) := by rw [h1]; field_simp
    rw [SetLike.mem_coe, e]
    exact div_mem (IntermediateField.subset_adjoin k S ⟨i, rfl⟩) (IntermediateField.subset_adjoin k S ⟨i₀, rfl⟩)
  have hx : x ∈ IntermediateField.adjoin k S := by rw [hS]; trivial
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (Algebra.adjoin k S))
    (⟨x, hx⟩ : IntermediateField.adjoin k S)
  refine ⟨a, a.2, s.1, s.1.2, fun h0 => nonZeroDivisors.coe_ne_zero s (Subtype.ext h0), congrArg Subtype.val e⟩

theorem w433318 : w171228 := by
  intro w197245 w452363 htwo k K _ _ _ _ n d y A hy
  have hσ : ∀ b, A.σ b ≠ 0 := A.ne
  have w348245 : ∀ b, IsFractionRing (A.ring b) K := fun b =>
    w936872 (w849060 A.w (A.σ b) (A.o 0) A.one (hσ b) A.top)
  have hq : ∀ b b', A.σ b / A.σ b' ∈ A.ring b' := fun b b' => Algebra.subset_adjoin ⟨A.s b, rfl⟩
  have w190203 : ∀ b b', A.σ b / A.σ b' ≠ 0 := fun b b' => div_ne_zero (hσ b) (hσ b')
  have hle' : ∀ b b', A.ring b' ≤ v108557 (A.ring b') (A.σ b / A.σ b') := fun b b' x hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ hx)
  have hle : ∀ b b', A.ring b ≤ v108557 (A.ring b') (A.σ b / A.σ b') := by
    intro b b'
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have e : A.w i / A.σ b = A.w i / A.σ b' * (A.σ b / A.σ b')⁻¹ := by
      have := hσ b; have := hσ b'; field_simp
    rw [SetLike.mem_coe]
    simp only
    rw [e]
    exact mul_mem (hle' b b' (Algebra.subset_adjoin ⟨i, rfl⟩)) (Algebra.subset_adjoin (mem_insert _ _))
  have hsub : ∀ b b', v108557 (A.ring b) (A.σ b' / A.σ b) ≤ v108557 (A.ring b') (A.σ b / A.σ b') := by
    intro b b'
    refine Algebra.adjoin_le (insert_subset_iff.2 ⟨?_, hle b b'⟩)
    rw [inv_div]
    exact hle' b b' (hq b b')
  have w032733 : ∀ b b', v108557 (A.ring b) (A.σ b' / A.σ b) = v108557 (A.ring b') (A.σ b / A.σ b') := fun b b' =>
    le_antisymm (hsub b b') (hsub b' b)
  have ev : ∀ b b' x, x ∈ v108557 (A.ring b') (A.σ b / A.σ b') →
      ∀ᶠ c in atTop, (A.σ b / A.σ b') ^ c * x ∈ A.ring b' := by
    intro b b' x hx
    obtain ⟨e, he⟩ := ((w452363 k K (A.ring b') _ (hq b b') (w190203 b b')).1 x).1 hx
    filter_upwards [eventually_ge_atTop e] with c hc
    rw [← Nat.add_sub_cancel' hc, pow_add, mul_comm ((A.σ b / A.σ b') ^ e), mul_assoc]
    exact mul_mem (pow_mem (hq b b') _) he
  have key : ∀ b b', ∀ᶠ c in atTop, (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧
      (A.σ b / A.σ b') ^ c * (A.w907786 b' / A.w907786 b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.w569275 b / A.w569275 b') ∈ A.ring b' := by
    intro b b'
    set R := v108557 (A.ring b') (A.σ b / A.σ b')
    have hR : IsFractionRing R K := w936872 fun x => by
      obtain ⟨a, ha, s, hs, hs0, e⟩ :=
        w849060 (k := k) A.w (A.σ b') (A.o 0) A.one (hσ b') A.top x
      exact ⟨a, hle' b b' ha, s, hle' b b' hs, hs0, e⟩
    have hc : w806482 k y R (A.z b) (A.a b) := by
      have := (w452363 k K (A.ring b) _ (hq b' b) (w190203 b' b)).2.2 n d y (A.z b) (A.a b) (A.w667821 b).2
      rwa [w032733 b b'] at this
    have hc' : w806482 k y R (A.z b') (A.a b') :=
      (w452363 k K (A.ring b') _ (hq b b') (w190203 b b')).2.2 n d y (A.z b') (A.a b') (A.w667821 b').2
    have h1 := htwo k K n d y R A.D (A.z b) (A.z b') (A.a b) (A.a b') hy hc hc'
    have h2 := htwo k K n d y R A.D (A.z b') (A.z b) (A.a b') (A.a b) hy hc' hc
    exact (eventually_all.2 fun i => ev b b' _ (hle b b' ((A.w667821 b).2.mem i).1)).and
      ((ev b b' _ h1.2.1).and (ev b b' _ h2.2.2))
  obtain ⟨c, hc⟩ := (eventually_all.2 fun b => eventually_all.2 (key b)).exists
  refine ⟨c, ?_, fun b => ?_⟩
  · intro O hO
    obtain ⟨j, -⟩ := (A.dom (A.o 0)).2 O hO
    obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => O.valuation (A.σ b))
      ⟨j, Finset.mem_univ _⟩
    have gen : ∀ i, A.w i / A.σ b ∈ O := by
      intro i
      obtain ⟨j, hj⟩ := (A.dom i).2 O hO
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (hσ b))]
      exact hj.trans (hb j (Finset.mem_univ _))
    refine ⟨b, fun x hx => ?_⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact gen i
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  · have := w348245 b
    have hvol : A.w907786 b ≠ 0 :=
      (htwo k K n d y (A.ring b) A.D (A.z b) (A.z b) (A.a b) (A.a b) hy (A.w667821 b).2 (A.w667821 b).2).1
    exact ⟨hvol, ((w197245 k K n).2 A.D).2.1 ⟨_, A.basis⟩ (A.z b) |>.2 hvol, w348245 b, hc b⟩

end w439130.w705092.v746865
