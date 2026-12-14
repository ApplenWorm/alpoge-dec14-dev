import P.M09808

namespace w439130.w902588.Pair.w776181

open Module

variable {k : Type} [Field k]

open Classical in
theorem w777198 [Infinite k] {ι : Type} [Fintype ι] (Y : Submodule k (ι → k)) (c : ℕ)
    (h : Fintype.card ι ≤ finrank k Y + c) :
    ∃ y ∈ Y, (Finset.univ.filter fun x => y x = 0).card ≤ c := by
  classical
  set B : Finset ι := Finset.univ.filter fun x => ∃ y ∈ Y, y x ≠ 0 with hB
  have key : ∀ s : Finset ι, s ⊆ B → ∃ y ∈ Y, ∀ x ∈ s, y x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, Y.zero_mem, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨y, hy, hy0⟩ := ih fun x hx => hs (Finset.mem_insert_of_mem hx)
      obtain ⟨z, hz, hza⟩ : ∃ z ∈ Y, z a ≠ 0 := by
        have := hs (Finset.mem_insert_self a s)
        simpa [hB] using this
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert a s).image fun x => -y x / z x)
      refine ⟨y + t • z, Y.add_mem hy (Y.smul_mem t hz), ?_⟩
      intro x hx h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      by_cases hzx : z x = 0
      · rw [hzx, mul_zero, add_zero] at h0
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hza hzx
        · exact hy0 x hx' h0
      · apply ht
        refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
        rw [div_eq_iff hzx]
        linear_combination -h0
  obtain ⟨y, hy, hy0⟩ := key B (Finset.Subset.refl B)
  refine ⟨y, hy, ?_⟩
  have hsub : (Finset.univ.filter fun x => y x = 0) ⊆ Finset.univ \ B := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun hxB => hy0 x hxB hx
  have hinj :
      Function.Injective ((LinearMap.funLeft k k (Subtype.val : B → ι)).comp Y.subtype) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v w573381 => ?_)
    apply Subtype.ext
    funext x
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ B
    · simpa using congrFun w573381 ⟨x, hx⟩
    · by_contra w713276
      exact hx (by
        simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, v.2, w713276⟩)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ] at h2
  omega

theorem w553848 {ι : Type} [Fintype ι] (part : ι → Fin 5) (Q : Submodule k (ι → k))
    (T : Fin 5 → Submodule k (ι → k)) (c : ℕ) (w082438 : ∀ i, T i ≤ Q)
    (hT : ∀ i, ∀ f ∈ T i, ∀ x, part x ≠ i → f x = 0)
    (hcard : ∀ i, (Finset.univ.filter fun x => part x = i).card ≤ finrank k (T i) + 5 * c) :
    Fintype.card ι ≤ finrank k Q + 25 * c := by
  classical
  let Φ : ((i : Fin 5) → T i) →ₗ[k] Q := ∑ i, (Submodule.inclusion (w082438 i)).comp (LinearMap.proj i)
  have hΦ : Function.Injective Φ := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v w573381 => ?_)
    funext i
    apply Subtype.ext
    funext x
    have hx : ∑ j, (v j : ι → k) x = 0 := by
      have := congrArg (fun q : Q => (q : ι → k) x) w573381
      simpa [Φ, LinearMap.sum_apply, Finset.sum_apply] using this
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
    by_cases hxi : part x = i
    · subst hxi
      rwa [Finset.sum_eq_single (part x) (fun j _ hj => hT j _ (v j).2 x (Ne.symm hj))
        (by simp)] at hx
    · exact hT i _ (v i).2 x hxi
  have h1 := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_pi_fintype] at h1
  have h2 : Fintype.card ι = ∑ i, (Finset.univ.filter fun x => part x = i).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (part x)
  have h3 : ∑ i : Fin 5, (Finset.univ.filter fun x => part x = i).card ≤
      ∑ i : Fin 5, (finrank k (T i) + 5 * c) := Finset.sum_le_sum fun i _ => hcard i
  rw [Finset.sum_add_distrib] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  omega

theorem w970788 (ι : Type) [Fintype ι] :
    ∃ part : ι → Fin 5,
      ∀ i, (Finset.univ.filter fun x => part x = i).card ≤ Fintype.card ι / 5 + 1 := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨fun x => ⟨(e x).val % 5, Nat.mod_lt _ (by norm_num)⟩, fun i => ?_⟩
  calc _ ≤ (Finset.range (Fintype.card ι / 5 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun x => (e x).val / 5)
        · intro x _
          simp only [Finset.mem_coe, Finset.mem_range]
          have := (e x).isLt
          omega
        · intro x hx y hy hxy
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
          have hx' := congrArg Fin.val hx
          have hy' := congrArg Fin.val hy
          simp only at hx' hy' hxy
          apply e.injective
          apply Fin.ext
          omega
    _ = _ := Finset.card_range _

end w439130.w902588.Pair.w776181
