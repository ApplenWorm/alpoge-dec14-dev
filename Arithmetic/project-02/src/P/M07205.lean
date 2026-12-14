import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem w682884 {κ Ω P : Type} [Field κ] [Field Ω] [Algebra κ Ω] [IsGalois κ Ω] {N : ℕ} (x : P → Fin N → Ω)
    (hx : ∀ p (σ : Ω ≃ₐ[κ] Ω), ∃ p', ∀ k, x p' k = σ (x p k)) (c : Fin N → Ω) (c0 : c ≠ 0)
    (hc : ∀ p, ∑ k, c k * x p k = 0) : ∃ a : Fin N → κ, a ≠ 0 ∧ ∀ p, ∑ k, algebraMap κ Ω (a k) * x p k = 0 := by
  induction h : (Finset.univ.filter fun k => c k ≠ 0).card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    obtain ⟨j, hj⟩ := Function.ne_iff.1 c0
    replace hj : c j ≠ 0 := hj
    have r : ∀ p, ∑ k, c k / c j * x p k = 0 := fun p => by simp only [div_mul_eq_mul_div, ← Finset.sum_div, hc, zero_div]
    by_cases hs : ∀ k (σ : Ω ≃ₐ[κ] Ω), σ (c k / c j) = c k / c j
    · choose a ha using fun k => IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 (hs k))
      exact ⟨a, fun h => by simpa [h, hj] using ha j, by simpa only [ha] using r⟩
    push Not at hs
    obtain ⟨k, σ, hk⟩ := hs
    subst h
    refine ih _ ?_ (fun i => σ (c i / c j) - c i / c j) (fun h => hk (sub_eq_zero.1 (congrFun h k))) (fun p => ?_) rfl
    · refine Finset.card_lt_card ⟨fun i => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mt fun h => by simp [h]
      · simpa [hj] using h (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    · obtain ⟨p', hp⟩ := hx p σ.symm
      have := congrArg σ (r p')
      simp only [map_sum, map_mul, hp, AlgEquiv.apply_symm_apply, map_zero] at this
      simp only [sub_mul, Finset.sum_sub_distrib, this, r, sub_zero]

theorem v932612 {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {ν N : ℕ} (x : Fin ν → Fin N → Ω)
    (hx : LinearIndependent Ω x) : ∃ l : Fin ν → Ω →ₗ[κ] κ, LinearIndependent κ fun j k => l j (x j k) := by
  have key : ∀ T : Finset (Fin ν), ∃ l : Fin ν → Ω →ₗ[κ] κ,
      LinearIndependent Ω fun j => if j ∈ T then fun k => algebraMap κ Ω (l j (x j k)) else x j := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simpa using hx⟩
    | insert j T hj ih =>
      obtain ⟨l, hl⟩ := ih
      have h1 := hl.notMem_span_image (s := {j}ᶜ) (x := j) (by simp)
      rw [if_neg hj] at h1
      let b := Basis.ofVectorSpace κ Ω
      obtain ⟨i, hi⟩ := not_forall.1 fun h : ∀ i, (fun k => algebraMap κ Ω (b.coord i (x j k))) ∈ _ => h1 (by
        have : x j = ∑ i ∈ Finset.univ.biUnion fun k => (b.repr (x j k)).support,
            b i • fun k => algebraMap κ Ω (b.coord i (x j k)) := funext fun k => by
          conv_lhs => rw [← b.linearCombination_repr (x j k), Finsupp.linearCombination_apply,
            Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun k => (b.repr (x j k)).support)
              (Finset.mem_univ k)) _ (by simp)]
          simp [Algebra.smul_def, mul_comm]
        exact this ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i))
      have e : ∀ i' ∈ ({j}ᶜ : Set (Fin ν)), (if i' ∈ T then fun k => algebraMap κ Ω (l i' (x i' k)) else x i') =
          if i' ∈ insert j T then fun k => algebraMap κ Ω (Function.update l j (b.coord i) i' (x i' k)) else x i' :=
        fun i' (h : i' ≠ j) => by simp [h]
      refine ⟨Function.update l j (b.coord i), ?_⟩
      rw [← linearIndepOn_univ_iff, ← Set.union_compl_self {j}, Set.singleton_union]
      exact ((hl.linearIndepOn _).congr e).insert (by rw [← Set.image_congr e]; simpa using hi)
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, Fintype.linearIndependent_iff.2 fun g hg j => (map_eq_zero (algebraMap κ Ω)).1
    (Fintype.linearIndependent_iff.1 hl (fun j => algebraMap κ Ω (g j)) (funext fun k => ?_) j)⟩
  simpa [Algebra.smul_def] using congrArg (algebraMap κ Ω) (congrFun hg k)

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ν N : ℕ}

theorem w879743 (W : Submodule O (Fin N → O)) (r₀ : (Fin N → O) →ₗ[O] O) (m : ℕ)
    (h : ∀ a ∉ maximalIdeal O ^ m, ∀ x, a • x ∈ W → r₀ x ∈ maximalIdeal O) :
    ∃ r : (Fin N → O) →ₗ[O] O, (∀ x, r x - r₀ x ∈ maximalIdeal O) ∧ ∀ x ∈ W, r x ∈ maximalIdeal O ^ m := by
  obtain ⟨n, bM, bN, f, a, snf⟩ := Submodule.smithNormalForm (Pi.basisFun O (Fin N)) W
  refine ⟨bM.constr O fun k => if r₀ (bM k) ∈ maximalIdeal O then 0 else r₀ (bM k), fun x => ?_, fun x hx => ?_⟩
  · rw [← bM.sum_repr x, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_smul, map_smul, ← smul_sub, Basis.constr_basis]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h
    exacts [sub_mem (zero_mem _) h, by simp]
  · have := congrArg W.subtype (bN.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    rw [← show _ = x from this, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul, W.subtype_apply, snf, map_smul, Basis.constr_basis]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h'
    exacts [by simp, Ideal.mul_mem_right _ _ (by_contra fun ha => h' (h _ ha _ (snf i ▸ (bN i).2)))]

theorem w999685 (r : Fin ν → Fin N → O) (h : LinearIndependent (ResidueField O) fun j k => residue O (r j k)) :
    ∃ ρ : Matrix (Fin N) (Fin N) O, IsUnit ρ.det ∧ ∀ (j : Fin N) (hj : j < ν), ρ j = r ⟨j, hj⟩ := by
  have key : ∀ n ≥ ν, n ≤ N → ∃ v : Fin n → Fin N → O, (LinearIndependent (ResidueField O) fun j k => residue O (v j k)) ∧
      ∀ (j : Fin n) (hj : j < ν), v j = r ⟨j, hj⟩ := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => ⟨r, h, fun _ _ => rfl⟩
    | succ n hn ih =>
      intro hN
      obtain ⟨v, v1, v2⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := exists_linearIndependent_snoc_of_lt_finrank v1 (by simp; omega)
      choose z hz using fun k => residue_surjective (y k)
      refine ⟨Fin.snoc v z, ?_, fun j => ?_⟩
      · convert hy using 2 with j
        induction j using Fin.lastCases <;> simp [hz]
      · induction j using Fin.lastCases with
        | last => exact fun hj => absurd hj (by simpa using hn)
        | cast j => simpa using v2 j
  obtain ⟨v, v1, v2⟩ := key N (by simpa using h.fintype_card_le_finrank) le_rfl
  refine ⟨.of v, ?_, v2⟩
  rw [← isUnit_map_iff (residue O), RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact v1

end w439130.w893729.Scheme
