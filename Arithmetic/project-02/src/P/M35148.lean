import P.M96061

namespace w439130.w733592.w805626

theorem w656541 {L : Type} [Field L] [CharZero L] {ι : Type}
    {τ : ι → L} (hτ : IsTranscendenceBasis ℚ τ) (D : Derivation ℚ L L) (hD : ∀ i, D (τ i) = 0) :
    D = 0 := by
  let K : IntermediateField ℚ L :=
    { carrier := {y | D y = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        simp [Derivation.leibniz, ha, hb]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        simp [ha, hb]
      zero_mem' := D.map_zero
      algebraMap_mem' := fun q => D.map_algebraMap q
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        simp [Derivation.leibniz_inv, ha] }
  have hK : IntermediateField.adjoin ℚ (Set.range τ) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hD)
  set F := IntermediateField.adjoin ℚ (Set.range τ)
  have : Algebra.IsAlgebraic F L := hτ.isAlgebraic_field
  have : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let D' : Derivation F L L := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        change D ((c : L) * x) = (c : L) * D x
        rw [Derivation.leibniz, show D (c : L) = 0 from hK c.2]
        simp }
    (fun a b => D.leibniz a b)
  ext y
  have h := D'.map_aeval (minpoly F y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul, eq_comm, mul_eq_zero] at h
  exact h.resolve_left
    ((Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero (minpoly.aeval F y))

theorem w739660 (w908336 : v893284) {L : Type} [Field L] [CharZero L] {p : ℕ} (τ : Fin p → L)
    (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ b : Module.Basis (Fin p) L (Derivation ℚ L L), ∀ a i, b a (τ i) = if a = i then 1 else 0 := by
  classical
  let τ' : Fin p → (⊤ : IntermediateField ℚ L) := fun i => ⟨τ i, trivial⟩
  have hτ' : IsTranscendenceBasis ℚ τ' := by
    rw [← IntermediateField.topEquiv.isTranscendenceBasis_iff]
    exact hτ
  obtain ⟨-, D, -, hD, -⟩ := w908336 ℚ L ⊤ ⊤ p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have hD' : ∀ a i, D a (τ i) = if a = i then 1 else 0 := hD
  have hli : LinearIndependent L D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun δ : Derivation ℚ L L => δ (τ i)) hc
    simpa [hD'] using this
  have w217862 : ⊤ ≤ Submodule.span L (Set.range D) := by
    intro δ _
    have h0 := w656541 hτ (δ - ∑ a, δ (τ a) • D a)
      (fun i => by simp [hD'])
    rw [sub_eq_zero.mp h0]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact ⟨Module.Basis.mk hli w217862, fun a i => by simp [hD']⟩

end w439130.w733592.w805626
