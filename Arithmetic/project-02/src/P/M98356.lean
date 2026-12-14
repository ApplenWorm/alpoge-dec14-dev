import P.M35447

noncomputable section

namespace w439130.w902588.w647378

namespace w764484

open IntermediateField
open scoped Classical

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] (i : k →+* k') (j : F →+* F')

theorem v229450 {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'} (hD : w076961 d' D)
    (hj : ∀ a, D (j a) = 0) (c : k') (a : F) : D (c • j a) = d' c • j a := by
  rw [Algebra.smul_def, Derivation.leibniz, hj, hD, smul_zero, zero_add, smul_eq_mul,
    Algebra.smul_def, mul_comm]

theorem w605045 {ι : Type} (v : ι → F) {d' : Derivation ℤ k' k'} {D : Derivation ℤ F' F'}
    (hD : w076961 d' D) (hj : ∀ a, D (j a) = 0) (c : ι →₀ k') :
    D (Finsupp.linearCombination k' (j ∘ v) c) =
      Finsupp.linearCombination k' (j ∘ v) (Finsupp.mapRange d' (map_zero d') c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => v229450 j hD hj _ _

theorem w101125 [CharZero k] [IsAlgClosed k] (w188932 : w723644) {c : k'}
    (hc : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) → d' c = 0) : c ∈ Set.range i := by
  let _ := i.toAlgebra
  have halg : IsAlgebraic k c := ((w188932 k k').2 c).2 hc
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible (k := k)
    (minpoly.irreducible halg.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one (A := k) (x := c) h1
  exact ⟨y, hy⟩

variable {i j}

theorem w857509 {ι : Type} (v : ι → F)
    (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)) (c : ι →₀ k')
    (h : ∀ s, c s ∈ Set.range i) : Finsupp.linearCombination k' (j ∘ v) c ∈ Set.range j := by
  choose e he using h
  refine ⟨∑ s ∈ c.support, algebraMap k F (e s) * v s, ?_⟩
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, hc, he, Algebra.smul_def]
  rfl

theorem w221339 {ι : Type} (v : ι → F)
    (w477261 : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v))) {x : F'}
    (hx : x ∈ Algebra.adjoin k' (Set.range j)) :
    x ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)) := by
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin k' (Set.range j)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  refine Submodule.span_le.2 ?_ hx'
  intro y hy
  have w005232 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j.toMonoidHom := by
    rw [Submonoid.closure_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := w005232 hy
  exact w477261 a

theorem w968401 [CharZero k] [IsAlgClosed k] {ι : Type} (v : ι → F)
    (w188932 : w723644) (hc : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a))
    (hgen : adjoin k' (Set.range j) = ⊤) (hli : LinearIndependent k' (j ∘ v))
    (w477261 : ∀ a, j a ∈ LinearMap.range (Finsupp.linearCombination k' (j ∘ v)))
    (hlift : ∀ d' : Derivation ℤ k' k', (∀ x, d' (i x) = 0) →
      ∃ D : Derivation ℤ F' F', w076961 d' D ∧ ∀ a, D (j a) = 0)
    (f : F') (hf : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), w076961 d' D →
      (∀ a, D (j a) = 0) → D f = 0) : f ∈ Set.range j := by
  have hinj : Function.Injective (Finsupp.linearCombination k' (j ∘ v)) := hli
  have hconst : ∀ p : ι →₀ k', (∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'),
      w076961 d' D → (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) p) = 0) →
      Finsupp.linearCombination k' (j ∘ v) p ∈ Set.range j := by
    intro p hp
    refine w857509 v hc p fun s => w101125 i w188932 fun d' hd' => ?_
    obtain ⟨D, hD, w319989⟩ := hlift d' hd'
    have h0 := hp d' D hD w319989
    rw [w605045 j v hD w319989] at h0
    have h1 := hinj (h0.trans (map_zero _).symm)
    simpa using DFunLike.congr_fun h1 s
  obtain ⟨r, hr, s, hs, hfx⟩ := mem_adjoin_iff_div.1 (hgen ▸ mem_top : f ∈ adjoin k' (Set.range j))
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hfx, hs0, div_zero, map_zero]⟩
  obtain ⟨q₀, hq₀⟩ := w221339 v w477261 hs
  obtain ⟨p₀, hp₀⟩ := w221339 v w477261 hr
  have hex : ∃ n, ∃ p q : ι →₀ k', Finsupp.linearCombination k' (j ∘ v) q ≠ 0 ∧
      f * Finsupp.linearCombination k' (j ∘ v) q = Finsupp.linearCombination k' (j ∘ v) p ∧
      q.support.card = n :=
    ⟨_, p₀, q₀, hq₀ ▸ hs0, by rw [hq₀, hp₀, hfx, div_mul_cancel₀ r hs0], rfl⟩
  obtain ⟨p, q, w190203, hpq, hn⟩ := Nat.find_spec hex
  have w076740 : q ≠ 0 := by
    rintro rfl
    exact w190203 (map_zero _)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, q s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact w076740 (Finsupp.ext h)
  have hu : (q s₀)⁻¹ ≠ 0 := inv_ne_zero hs₀
  have w944487 : Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero hu w190203
  have hpq' : f * Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q) =
      Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • p) := by
    rw [map_smul, map_smul, mul_smul_comm, hpq]
  have hsupp : ((q s₀)⁻¹ • q).support = q.support := Finsupp.support_smul_eq hu
  have w705995 : ((q s₀)⁻¹ • q) s₀ = 1 := by
    rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hs₀]
  have w225853 : ∀ (d' : Derivation ℤ k' k') (D : Derivation ℤ F' F'), w076961 d' D →
      (∀ a, D (j a) = 0) → D (Finsupp.linearCombination k' (j ∘ v) ((q s₀)⁻¹ • q)) = 0 := by
    intro d' D hD w319989
    by_contra w713276
    have h1 := congrArg D hpq'
    rw [Derivation.leibniz, hf d' D hD w319989, smul_zero, add_zero, smul_eq_mul] at h1
    rw [w605045 j v hD w319989] at w713276 h1
    rw [w605045 j v hD w319989] at h1
    have hlt : (Finsupp.mapRange d' (map_zero d') ((q s₀)⁻¹ • q)).support.card <
        Nat.find hex := by
      rw [← hn, ← hsupp]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset Finsupp.support_mapRange).2 ⟨s₀, ?_, ?_⟩
      · rw [Finsupp.mem_support_iff, w705995]
        exact one_ne_zero
      · rw [Finsupp.mem_support_iff, not_not, Finsupp.mapRange_apply, w705995,
          Derivation.map_one_eq_zero]
    exact Nat.find_min hex hlt ⟨_, _, w713276, h1, rfl⟩
  obtain ⟨a, ha⟩ := hconst _ w225853
  obtain ⟨a', ha'⟩ := hconst ((q s₀)⁻¹ • p) fun d' D hD w319989 => by
    rw [← hpq', Derivation.leibniz, hf d' D hD w319989, w225853 d' D hD w319989, smul_zero, smul_zero,
      add_zero]
  refine ⟨a' / a, ?_⟩
  rw [map_div₀, ha, ha', ← hpq', mul_div_cancel_right₀ _ w944487]

end w764484

open w764484 in
theorem w193816 : w769297 := by
  unfold w769297 w476736
  intro _ w188932 hA k F k' F' _ _ _ hF _ _ _ _ i j hE f hf
  have := hF.w026728
  have := hF.w734117
  obtain ⟨-, -, -, hli, -, -, -, w197245⟩ := hA k F k' F' i j hE
  set b := Module.Basis.ofVectorSpace k F
  refine w968401 b w188932 hE.comm hE.gen (hli _ _ b.linearIndependent) ?_ ?_ f hf
  · intro a
    rw [Finsupp.range_linearCombination]
    have h := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [← h, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Algebra.smul_def, map_mul, hE.comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro d' hd'
    obtain ⟨D, hD, w319989⟩ := w197245 0 0 d' (fun c => by simp) (fun c => by simp [hd'])
    exact ⟨D, hD, fun a => by simp [w319989]⟩

end w439130.w902588.w647378
