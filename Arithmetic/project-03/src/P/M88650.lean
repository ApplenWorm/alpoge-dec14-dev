import P.M71681

noncomputable section

namespace w439130.w611278.w732448

open Function

namespace w709761

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem w487458 : CharP (v251379 k) p :=
  charP_of_injective_algebraMap (algebraMap k (v251379 k)).injective p

theorem w021852 (u : v251379 k) {x : v251379 k} (hx : IsAlgebraic k x) :
    x ∈ v942309 u :=
  hx.isIntegral.tower_top

theorem w057370 {s : Set (v251379 k)} (σ : w386139 s) {x : v251379 k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (v251379 k ≃ₐ[k] v251379 k)
      (insert (v910903 k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem v728609 (w220534 : v745445) (w250974 : w675371) {s : Set (v251379 k)}
    (v : Finset (v251379 k))
    (w573381 : ∀ y ∈ v942309 (v910903 k), ∀ y' ∈ v942309 (v910903 k)⁻¹,
      (∀ σ ∈ w386139 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ v942309 (v910903 k),
        ∃ a' ∈ v942309 (v910903 k)⁻¹, (∀ σ ∈ w386139 s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (v251379 k)) (v : Set (v251379 k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (w386139 s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, v619793 (χ j)) (τ : ι → w386139 s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := w487458 (k := k) (p := p)
  choose y hy w029413 using fun j => w250974 k p s (χ j) (v910903 k) (Or.inl rfl) (hχ j)
  choose y' hy' w664326 using fun j => w250974 k p s (χ j) (v910903 k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ w386139 s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := w029413 j ⟨σ, hσ⟩
    have h2 := w664326 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' w218583 hw using fun j => w573381 (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra w262220
  have hlt := not_le.mp w262220
  have hnot : ¬ LinearIndependent (algebraicClosure k (v251379 k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (v251379 k))
        (v : Set (v251379 k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (v251379 k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, w271445, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : v251379 k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : v251379 k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : v251379 k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have w040837 : ∀ j, IsAlgebraic k (g j : v251379 k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have w970366 : c ∈ v942309 (v910903 k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (w021852 _ (w040837 j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have w536415 : c ∈ v942309 (v910903 k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (w021852 _ (w040837 j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have w617200 := w057370 (τ w271445) (w220534 k c w970366 w536415)
  have w424931 : ∀ j, (τ w271445).1 (y j) = y j + if w271445 = j then 1 else 0 := by
    intro j
    have h := w029413 j (τ w271445)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ w271445).1 ((g j : v251379 k) * (y j ^ p ^ i j - a j)) =
      (g j : v251379 k) * (y j ^ p ^ i j - a j) + if w271445 = j then (g j : v251379 k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, w424931, w057370 (τ w271445) (w040837 j), w218583 j _ (τ w271445).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have w399197 : (τ w271445).1 c = c + (g w271445 : v251379 k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g w271445 : v251379 k) = 0 := by
    have := w399197.symm.trans w617200
    simpa using this
  exact hj0 (by simpa using h0)

end w709761

open w709761 in
theorem w709761 : w894963 := by
  intro w220534 w250974 w708589 k _ p _ _ s hs
  obtain ⟨v, w573381⟩ := w708589 k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have w354342 : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule w354342
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (w386139 s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := v728609 w220534 w250974 v w573381 ψ ?_ τ ?_
    · simpa using key
    · intro x
      obtain ⟨⟨s', hs', h1⟩, h2⟩ := hχ
      refine ⟨⟨s', hs', fun σ hσ => ?_⟩, fun σ O hO hc => ?_⟩
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h1 σ hσ)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h2 σ O hO hc)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
    · intro x y
      simp only [ψ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeRight_apply_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, hτ x]
      have hb := Module.Basis.extend_apply_self ht' (e x)
      rw [show Additive.ofMul (Additive.toMul x.1) = ((e x : _) : Additive H) from rfl, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have w713276 : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, w713276]
  have hrank := rank_le hind
  have hlt : Module.rank (ZMod p) (Additive H) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  have hmf : Module.Finite (ZMod p) (Additive H) :=
    (@Module.rank_lt_aleph0_iff (ZMod p) (Additive H) _ _ _ (Module.Free.of_divisionRing _ _)
      _).mp hlt
  have hfr := Module.finrank_le_of_rank_le hrank
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) _ _ _ hmf
  have : Finite (Additive H) := @Module.finite_of_finite (ZMod p) (Additive H) _ _ _ _ hmf
  have : Finite H := (inferInstance : Finite (Additive H))
  have hfin : (Set.range χ).Finite := by
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, ← MonoidHom.coe_range]
  have hH : Nat.card (↥(χ.range : Set M)) = Nat.card (Additive H) := rfl
  rw [hH, hcard, Nat.card_zmod]
  exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr

end w439130.w611278.w732448
