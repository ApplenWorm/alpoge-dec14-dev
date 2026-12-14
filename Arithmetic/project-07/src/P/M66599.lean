module

public import P.M02194

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace w357961.w075803.w594725

section Pi
variable {α : Type} [MeasurableSpace α] {σ τ : Type} [Fintype σ] [Fintype τ]
  (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]

theorem w141586 (e : τ ↪ σ) :
    (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext b
  exact (measurePreserving_eval μ (e b)).map_eq

theorem w865550 (a : σ) (e : τ → σ) (he : ∀ b, e b ≠ a) :
    (Measure.pi μ).map (fun x => (x a, fun b => x (e b))) =
      ((Measure.pi μ).map fun x => x a).prod ((Measure.pi μ).map fun x b => x (e b)) := by
  classical
  have hi : iIndepFun (fun (s : σ) (x : σ → α) => x s) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id
  have hd : Disjoint ({a} : Finset σ) (Finset.univ.image e) := by simpa using he
  have h : IndepFun (fun x : σ → α => x a) (fun x b => x (e b)) (Measure.pi μ) :=
    (hi.indepFun_finset _ _ hd fun s => measurable_pi_apply s).comp
    (φ := fun y : ({a} : Finset σ) → α => y ⟨a, Finset.mem_singleton_self a⟩)
    (ψ := fun (y : Finset.univ.image e → α) b => y ⟨e b, Finset.mem_image_of_mem e (Finset.mem_univ b)⟩)
    (by fun_prop) (by fun_prop)
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (Measurable.of_eval fun b => measurable_pi_apply (e b)).aemeasurable).1 h

theorem w592048 (ν : τ → Measure α) [∀ b, IsProbabilityMeasure (ν b)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun c => Sum.elim c.1 c.2) = Measure.pi (Sum.elim μ ν) := by
  have : ∀ s, IsProbabilityMeasure (Sum.elim μ ν s) := by rintro (s | s) <;> simp only [Sum.elim] <;> infer_instance
  have h := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : σ ⊕ τ => α) (Sum.elim μ ν)).map_eq
  refine Eq.trans ?_ h
  rfl

theorem w072918 (ν : Measure α) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi μ)).map (fun c (o : Option σ) => o.elim c.1 c.2) =
      Measure.pi fun o : Option σ => o.elim ν μ := by
  have : ∀ o : Option σ, IsProbabilityMeasure (o.elim ν μ) := by
    rintro (_ | s) <;> simp only [Option.elim] <;> infer_instance
  have hm : Measurable fun (c : α × (σ → α)) (o : Option σ) => o.elim c.1 c.2 := by
    refine Measurable.of_eval ?_
    rintro (_ | s) <;> simp only [Option.elim] <;> fun_prop
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun (c : α × (σ → α)) (o : Option σ) => o.elim c.1 c.2) ⁻¹' Set.univ.pi s =
      s none ×ˢ Set.univ.pi fun a => s (some a) := by
    ext c
    simp [Option.forall]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]
  rfl

theorem w184178 (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Unit => ν).map (fun x => x ()) = ν :=
  (measurePreserving_eval (fun _ : Unit => ν) ()).map_eq

theorem w969044 (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.map (fun x (_ : Unit) => x) = Measure.pi fun _ : Unit => ν :=
  (measurePreserving_funUnique ν Unit).symm.map_eq
end Pi

section Box
noncomputable def box (z : ℝ) : Finset ℤ := Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋

theorem w839673 (z : ℝ) : 0 ∈ box z := by
  simp [box, Int.floor_nonneg, (Real.exp_pos z).le]

theorem v936090 {z : ℝ} {x : ℤ} : x ∈ box z ↔ |(x : ℝ)| ≤ Real.exp z := by
  rw [box, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

theorem w038145 (z : ℝ) : w631431 z = uniformOn (box z : Set ℤ) := by
  rw [w631431, box, Finset.coe_Icc]

theorem w113024 (z : ℝ) : IsProbabilityMeasure (w631431 z) := by
  rw [w038145]
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨0, w839673 z⟩

theorem w851286 (z : ℝ) (x : ℤ) :
    w631431 z {x} = if x ∈ box z then ((box z).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [w038145, ← Finset.coe_singleton, uniformOn_apply_finset]
  split_ifs with h
  · simp [Finset.inter_singleton_of_mem h]
  · simp [Finset.inter_singleton_of_notMem h]

theorem w933018 (z : ℝ) : w631431 z {x | Real.exp z < |(x : ℝ)|} = 0 := by
  rw [w038145, uniformOn_eq_zero_iff (Finset.finite_toSet _)]
  ext x
  simp [v936090]
end Box

end w357961.w075803.w594725
