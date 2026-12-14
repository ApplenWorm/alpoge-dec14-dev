import P.M40708

namespace w595962

open Module IntermediateField

private theorem w001942 {κ L L' K K' : Type} (Ω : Type) [Finite κ] [Field L] [Field L'] [Field K] [Field K']
    [Field Ω] [IsAlgClosed Ω] [Algebra L L'] [Algebra L K] [Algebra L K'] [Algebra L' K'] [Algebra K K']
    [IsScalarTower L L' K'] [IsScalarTower L K K'] [Algebra K Ω] [Algebra L Ω] [IsScalarTower L K Ω]
    [FiniteDimensional L L'] (m : κ → K) : ∃ (φ : L' →ₐ[L] Ω)
      (w : Fin (finrank L' (Submodule.span L' (Set.range fun f => algebraMap K K' (m f)))) → Ω),
      ∀ f, ∃ c : _ → L', algebraMap K Ω (m f) = ∑ i, φ (c i) * w i := by
  have := FiniteDimensional.span_of_finite L' (Set.finite_range fun f => algebraMap K K' (m f))
  obtain ⟨v, w573381, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq L' (Set.range fun f => algebraMap K K' (m f))
  choose σ hσ using w573381
  let j : L' →+* algebraicClosure K K' := (algebraMap L' K').codRestrict _ fun c =>
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := L) c).algebraMap.tower_top)
  let ψ : algebraicClosure K K' →ₐ[K] Ω := IsAlgClosed.lift
  have hj : ∀ l, j (algebraMap L L' l) = algebraMap K _ (algebraMap L K l) := fun l => Subtype.ext <|
    (IsScalarTower.algebraMap_apply L L' K' l).symm.trans (IsScalarTower.algebraMap_apply L K K' l)
  refine ⟨⟨(ψ : _ →+* Ω).comp j, fun l => ?_⟩, fun i => algebraMap K Ω (m (σ i)), fun f => ?_⟩
  · exact (congrArg ψ (hj l)).trans ((ψ.commutes _).trans (IsScalarTower.algebraMap_apply L K Ω l).symm)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L').1
      (hs.ge (Submodule.subset_span (Set.mem_range_self f)))
    have e : algebraMap K (algebraicClosure K K') (m f) = ∑ i, j (c i) * algebraMap K _ (m (σ i)) := by
      refine Subtype.ext (hc.symm.trans ?_)
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hσ, Algebra.smul_def]; rfl
    refine ⟨c, ?_⟩
    rw [← ψ.commutes, e, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ψ.commutes]; rfl

private theorem w176930 {ι F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω]
    [Algebra F Ω] [IsScalarTower F E Ω] {g t : ℕ} {x : ι → Ω} {W : Submodule F Ω} [FiniteDimensional F W]
    (dim : finrank F W < (t + 1) ^ (g + 1)) (hW : ∀ f : Fin ((g + 1) * t) → ι, ∏ j, x (f j) ∈ W) {r : Fin g → E}
    (free : AlgebraicIndependent F r) {u : Ω} (u₀ : u ≠ 0) (hu : u ∈ Submodule.span F (Set.range x))
    (hr : ∀ j, algebraMap E Ω (r j) * u ∈ Submodule.span F (Set.range x)) (b : ι) :
    ∃ P : Polynomial E, P ≠ 0 ∧ P.natDegree ≤ t ∧ Polynomial.aeval (x b / u) P = 0 := by
  set S := Submodule.span F (Set.range x) with hS
  have w226031 : S ^ ((g + 1) * t) ≤ W := by
    rw [hS, Submodule.span_pow, Submodule.span_le]
    intro y hy
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
    choose σ hσ using fun j => (f j).2
    rw [List.prod_ofFn]
    simpa only [hσ, SetLike.mem_coe] using hW σ
  have hp : ∀ (y : Ω) (e : Fin (t + 1)), y * u ∈ S → y ^ (e : ℕ) * u ^ t ∈ S ^ t := fun y e hy => by
    have := Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hy e) (Submodule.pow_mem_pow _ hu (t - e))
    rwa [← pow_add, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' e.is_le] at this
  have hq : ∀ (e : Fin g → Fin (t + 1)) (s : Finset (Fin g)),
      ∏ j ∈ s, (algebraMap E Ω (r j) ^ (e j : ℕ) * u ^ t) ∈ S ^ (s.card * t) := fun e s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm, pow_add]
      exact Submodule.mul_mem_mul (hp _ _ (hr j)) ih
  have h1 : LinearIndependent F fun e : Fin g → Fin (t + 1) => ∏ j, r j ^ (e j : ℕ) := by
    have := ((MvPolynomial.basisMonomials (Fin g) F).linearIndependent.map' (MvPolynomial.aeval r).toLinearMap
      (LinearMap.ker_eq_bot.2 free)).comp
        (fun e : Fin g → Fin (t + 1) => Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ))
        fun e e' h => funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) j)
    convert this using 2 with e
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  have h2 : ¬ LinearIndependent E fun e : Fin (t + 1) => (x b / u) ^ (e : ℕ) := fun h2 => by
    have h3 := (linearIndependent_smul h1 h2).map' (LinearMap.mulRight F (u ^ ((g + 1) * t)))
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ u₀)))
    have h4 : ∀ e : (Fin g → Fin (t + 1)) × Fin (t + 1),
        ((∏ j, r j ^ (e.1 j : ℕ)) • (x b / u) ^ (e.2 : ℕ)) * u ^ ((g + 1) * t) ∈ W := fun e => by
      have := Submodule.mul_mem_mul (hq e.1 Finset.univ) (hp (x b / u) e.2
        (by rw [div_mul_cancel₀ _ u₀]; exact Submodule.subset_span ⟨b, rfl⟩))
      rw [← pow_add, Finset.card_fin, ← add_one_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin] at this
      convert w226031 this using 1
      simp only [Algebra.smul_def, map_prod, map_pow]
      ring
    have h5 := (LinearIndependent.of_comp W.subtype (v := fun e => ⟨_, h4 e⟩) (by exact h3)).fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_succ] at h5
    exact h5.not_gt dim
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h2
  refine ⟨∑ e : Fin (t + 1), Polynomial.monomial e (c e), fun h => hi ?_,
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => (Polynomial.natDegree_monomial_le _).trans e.is_le, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · i) h
  · simpa only [map_sum, Polynomial.aeval_monomial, Algebra.smul_def] using hc

private theorem w348672 {ι L L' K K' L'' E Ω : Type} [Fintype ι] [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] [FiniteDimensional L L'] [Algebra.IsSeparable L L'] {g t : ℕ} {x : ι → K}
    (gen : adjoin L (Set.range x) = ⊤) {o : ι} (one : x o = 1)
    (dim : finrank L' (Submodule.span L' (Set.range fun f : Fin ((g + 1) * t) → ι =>
      algebraMap K K' (∏ j, x (f j)))) < (t + 1) ^ (g + 1))
    [Field L''] [Field E] [Field Ω] [IsAlgClosed Ω] [Algebra L L''] [Algebra L'' E] [Algebra E Ω] [Algebra L'' Ω]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower L L'' Ω] [IsScalarTower L K Ω] [IsScalarTower L'' E Ω]
    {r : Fin g → E} (free : AlgebraicIndependent L'' r) {u : Ω} (u₀ : u ≠ 0)
    (hu : u ∈ Submodule.span L'' (Set.range (algebraMap K Ω ∘ x)))
    (hr : ∀ j, algebraMap E Ω (r j) * u ∈ Submodule.span L'' (Set.range (algebraMap K Ω ∘ x))) :
    ∃ T : IntermediateField E Ω, FiniteDimensional E T ∧ finrank E T ≤ finrank L L' * t ^ Fintype.card ι ∧
      ∀ k, algebraMap K Ω k ∈ T := by
  let _ : Algebra L E := ((algebraMap L'' E).comp (algebraMap L L'')).toAlgebra
  have _ : IsScalarTower L E Ω := .of_algebraMap_eq fun l =>
    (IsScalarTower.algebraMap_apply L L'' Ω l).trans (IsScalarTower.algebraMap_apply L'' E Ω _)
  obtain ⟨φ, w, hw⟩ := w001942 (L := L) (L' := L') (K' := K') Ω fun f : Fin ((g + 1) * t) → ι => ∏ j, x (f j)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L L'
  have int : ∀ c, IsIntegral L (φ c) := fun c => (Algebra.IsIntegral.isIntegral c).map φ
  obtain ⟨f₁, d₁⟩ := w478772 (E := E) (D := finrank L L') (x := fun _ : Unit => φ α) fun _ =>
    ⟨(minpoly L α).map (algebraMap L E), Polynomial.map_ne_zero (minpoly.ne_zero_of_finite L α),
      Polynomial.natDegree_map_le.trans (minpoly.natDegree_le α), by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have m₁ : φ α ∈ adjoin E (Set.range fun _ : Unit => φ α) := subset_adjoin _ _ ⟨(), rfl⟩
  generalize adjoin E (Set.range fun _ : Unit => φ α) = E' at f₁ d₁ m₁
  have mem : ∀ c, φ c ∈ E' := fun c =>
    (hα.ge.trans ((adjoin_simple_le_iff (K := (E'.restrictScalars L).comap φ)).2 m₁)) mem_top
  have _ : IsScalarTower L'' E' Ω := .of_algebraMap_eq fun _ => rfl
  let F := algebraicClosure L'' E'
  have := FiniteDimensional.span_of_finite F (Set.finite_range w)
  obtain ⟨f₂, d₂⟩ := w478772 (w176930 (F := F) (x := algebraMap K Ω ∘ x)
    (W := Submodule.span F (Set.range w)) (((finrank_range_le_card w).trans_eq (Fintype.card_fin _)).trans_lt dim)
    (fun f => by
      obtain ⟨c, hc⟩ := hw f
      refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => ⟨⟨_, mem (c i)⟩, mem_algebraicClosure_iff'.2
        ((isIntegral_algebraMap_iff (B := Ω)).1 (int (c i)).tower_top)⟩, ?_⟩
      rw [map_prod] at hc
      exact hc.symm)
    ((free.map' (f := IsScalarTower.toAlgHom L'' E E') (algebraMap E E').injective).extendScalars F) u₀
    (Submodule.span_subset_span L'' F _ hu) fun j => Submodule.span_subset_span L'' F _ (hr j))
  have m₂ := subset_adjoin E' (Set.range fun b => (algebraMap K Ω ∘ x) b / u)
  generalize adjoin E' (Set.range fun b => (algebraMap K Ω ∘ x) b / u) = T at f₂ d₂ m₂
  have _ : IsScalarTower E E' T := .of_algebraMap_eq fun _ => rfl
  have f₃ : FiniteDimensional E T := Module.Finite.trans E' T
  have _ : Module.Free E' T := .of_divisionRing _ _
  have d₃ : finrank E T ≤ finrank L L' * t ^ Fintype.card ι :=
    (finrank_mul_finrank E E' T).symm.trans_le (Nat.mul_le_mul (by simpa using d₁) d₂)
  refine ⟨T.restrictScalars E, f₃, d₃, fun k => (gen.ge.trans ((adjoin_le_iff
    (T := ((T.restrictScalars E).restrictScalars L).comap (IsScalarTower.toAlgHom L K Ω))).2 ?_)) mem_top⟩
  rintro _ ⟨b, rfl⟩
  have := T.div_mem (m₂ ⟨b, rfl⟩) (m₂ ⟨o, rfl⟩)
  simp only [Function.comp_apply, one, map_one] at this
  rwa [div_div_div_cancel_right₀ u₀, div_one] at this

theorem w045961 {ι L L' K K' : Type} [Fintype ι] [Field L] [Field L'] [Field K] [Field K'] [Algebra L L']
    [Algebra L K] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    [FiniteDimensional L L'] [Algebra.IsSeparable L L'] {g t : ℕ} {x : ι → K} (gen : adjoin L (Set.range x) = ⊤)
    {o : ι} (one : x o = 1)
    (dim : finrank L' (Submodule.span L' (Set.range fun f : Fin ((g + 1) * t) → ι =>
      ∏ j, algebraMap K K' (x (f j)))) < (t + 1) ^ (g + 1))
    (L'' K'' : Type) [Field L''] [Field K''] [Algebra L L''] [Algebra L'' K''] [Algebra K K''] [Algebra L K'']
    [IsScalarTower L L'' K''] [IsScalarTower L K K''] {a : Fin (g + 1) → ι → L''} {u : Fin (g + 1) → K''}
    (hu : ∀ j, u j = ∑ c, algebraMap L'' K'' (a j c) * algebraMap K K'' (x c))
    (top : adjoin L'' (Set.range (algebraMap K K'')) = ⊤)
    (free : AlgebraicIndependent L'' fun j : Fin g => u j.succ / u 0) :
    FiniteDimensional (adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)) K'' ∧
      finrank (adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)) K'' ≤ finrank L L' * t ^ Fintype.card ι := by
  have m := subset_adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)
  generalize adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0) = E at m ⊢
  let Ω := AlgebraicClosure K''
  let ψ := IsScalarTower.toAlgHom E K'' Ω
  have span : ∀ j, ψ (u j) ∈ Submodule.span L'' (Set.range (algebraMap K Ω ∘ x)) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun L'').2 ⟨a j, by
      rw [hu, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, Algebra.smul_def]; rfl⟩
  obtain ⟨v, v₀, w573381, hr⟩ : ∃ v : Ω, v ≠ 0 ∧ v ∈ Submodule.span L'' (Set.range (algebraMap K Ω ∘ x)) ∧
      ∀ j : Fin g, ψ (u j.succ / u 0) * v ∈ Submodule.span L'' (Set.range (algebraMap K Ω ∘ x)) := by
    by_cases u₀ : u 0 = 0
    · exact ⟨1, one_ne_zero, Submodule.subset_span ⟨o, by simp [one]⟩, fun j =>
        (free.ne_zero j (by rw [u₀, div_zero])).elim⟩
    · exact ⟨ψ (u 0), (map_ne_zero ψ).2 u₀, span 0, fun j => by
        rw [← map_mul, div_mul_cancel₀ _ u₀]
        exact span _⟩
  rw [show (fun f : Fin ((g + 1) * t) → ι => ∏ j, algebraMap K K' (x (f j))) =
    fun f => algebraMap K K' (∏ j, x (f j)) from funext fun f => (map_prod _ _ _).symm] at dim
  obtain ⟨T, f, d, hT⟩ := w348672 (K' := K') (E := E) gen one dim
    (r := fun j => ⟨_, m ⟨j, rfl⟩⟩) (.of_comp E.val free) v₀ w573381 hr
  have mem : ∀ k, ψ k ∈ T.toSubmodule := fun k =>
    (top.ge.trans ((adjoin_le_iff (T := (T.comap ψ).restrictScalars L'')).2 (Set.range_subset_iff.2 hT))) mem_top
  have inj : Function.Injective (ψ.toLinearMap.codRestrict _ mem) := fun _ _ h =>
    ψ.injective (congrArg Subtype.val h)
  have : FiniteDimensional E T.toSubmodule := f
  exact ⟨.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans d⟩

end w595962
