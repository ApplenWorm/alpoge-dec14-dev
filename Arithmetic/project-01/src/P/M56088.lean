import P.M17130
import P.M00384

set_option autoImplicit false
noncomputable section
namespace w810138.w527224.I

theorem w242472 : w837773 := fun Ω _ k K c A B h1 h2 => by
  suffices ∀ s : Finset (Fin k), (B ∩ ⋃ i ∈ s, A i).ncard * K ≤ c * (⋃ i ∈ s, A i).ncard by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    by_cases h : ∃ j ∈ s, A i = A j
    · obtain ⟨j, hj, e⟩ := h
      rwa [e, Set.union_eq_right.2 (Finset.subset_set_biUnion_of_mem hj)]
    · have d : Disjoint (A i) (⋃ j ∈ s, A j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
        (h1 i j).resolve_left fun e => h ⟨j, hj, e⟩
      rw [Set.inter_union_distrib_left, Set.ncard_union_eq d, mul_add]
      exact (Nat.mul_le_mul_right K (Set.ncard_union_le _ _)).trans (add_mul _ _ K ▸ add_le_add (h2 i) ih)

theorem v467792 (w691979 : w664723) : w947552 := fun G Ω _ _ π lam B K c H _ _ h1 h2 h3 h4 => by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨p, hp⟩ : ∃ p : G ⧸ H → Ω, ∀ a : G, p a = π a := ⟨fun q => π q.out, fun a => by
    have := h2 a _ (QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (a : G ⧸ H)))
    rwa [div_mul_cancel] at this⟩
  have k : ∀ D : Set Ω, (Finset.univ.filter fun q => p q ∈ D).card =
      (D ∩ Set.range π).ncard * (Finset.univ.filter fun q => p q = π 1).card := fun D => by
    rw [Set.ncard_eq_toFinset_card _, Finset.card_eq_sum_card_fiberwise (f := p)
      (t := (D ∩ Set.range π).toFinite.toFinset) fun q hq => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        simpa [hp] using hq]
    refine Finset.sum_const_nat fun ω hω => ?_
    obtain ⟨h5, a, rfl⟩ := (Set.Finite.mem_toFinset _).1 hω
    refine Finset.card_bijective _ (Group.mulLeft_bijective ((a⁻¹ : G) : G ⧸ H)) fun q => ?_
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← QuotientGroup.mk_mul, hp]
    refine ⟨fun h => inv_mul_cancel a ▸ h1 _ _ _ h.2, fun h => ?_⟩
    have := h1 _ _ a h
    rw [mul_inv_cancel_left, mul_one] at this
    exact ⟨this ▸ h5, this⟩
  have := w691979 G (G ⧸ H) (QuotientGroup.mk' H) (Finset.univ.filter fun q => p q ∈ B) K c lam
    (QuotientGroup.mk'_surjective H) h4 fun a ha => h3 a (hp a ▸ (Finset.mem_filter.1 ha).2)
  have w456038 := k Set.univ
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Set.univ_inter] at w456038
  rw [k, w456038, mul_right_comm, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this (Finset.card_pos.2 ⟨(1 : G), Finset.mem_filter.2
    ⟨Finset.mem_univ _, hp 1⟩⟩)

theorem w031609 : w435401 := fun g M E F _ _ ι O l v v' ω z U U' t => by
  have h : (O.comap ι).valuation.IsEquiv (O.valuation.comap ι) := Valuation.isEquiv_of_val_le_one fun x =>
    ((O.comap ι).valuation_le_one_iff x).trans (O.valuation_le_one_iff (ι x)).symm
  have w456038 : ∀ x, (O.comap ι).valuation x < 1 ↔ O.valuation (ι x) < 1 := fun x => h.lt_one_iff_lt_one
  have w475049 : ∀ x y (a b : ℕ), (O.comap ι).valuation x ^ a = (O.comap ι).valuation y ^ b ↔
      O.valuation (ι x) ^ a = O.valuation (ι y) ^ b := fun x y a b => by
    simp only [← map_pow]
    exact h.eq_iff
  have w303567 : ∀ a, v667774 ω U U' (O.comap ι) a ↔ v667774 (ι ω) (ι ∘ U) (ι ∘ U') O a := fun a => by
    simp only [v667774, w456038, map_sub, map_mul ι, map_pow ι, Function.comp_apply]
  refine ⟨w456038 z, by simp only [w870515, w303567], ?_⟩
  cases t <;> simp only [v747052, w303567, w812906, w475049, Function.comp_apply]

end w810138.w527224.I
