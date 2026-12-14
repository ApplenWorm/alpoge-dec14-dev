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
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  set t : σ → Set α := fun a => {y | ∀ b, e b = a → y ∈ s b} with ht
  have hpre : (fun (x : σ → α) b => x (e b)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, ht, Set.mem_ofPred_eq]
    exact ⟨fun h a b hb => by subst hb; exact h b, fun h b => h (e b) b rfl⟩
  have hte (b : τ) : t (e b) = s b := by ext y; simp [ht, e.injective.eq_iff]
  have w313712 (a : σ) (ha : a ∉ Finset.univ.map e) : μ a (t a) = 1 := by
    have : t a = Set.univ := by
      ext y; simp only [ht, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro b hb; subst hb; exact absurd (Finset.mem_map_of_mem e (Finset.mem_univ b)) ha
    rw [this, measure_univ]
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ _) fun a _ => w313712 a,
    Finset.prod_map]
  simp only [hte]

theorem w865550 (a : σ) (e : τ → σ) (he : ∀ b, e b ≠ a) :
    (Measure.pi μ).map (fun x => (x a, fun b => x (e b))) =
      ((Measure.pi μ).map fun x => x a).prod ((Measure.pi μ).map fun x b => x (e b)) := by
  classical
  have hΦ := measurePreserving_piEquivPiSubtypeProd μ (· = a)
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : σ => α) (· = a)
  set P₁ := @Measure.pi {i // i = a} (fun _ => α) (Subtype.fintype _) _ fun i => μ i
  set P₂ := @Measure.pi {i // ¬ i = a} (fun _ => α) (Subtype.fintype _) _ fun i => μ i
  set F₁ := fun y : {i // i = a} → α => y ⟨a, rfl⟩
  set F₂ := fun (z : {i // ¬ i = a} → α) b => z ⟨e b, he b⟩
  have m₁ : Measurable F₁ := measurable_pi_apply _
  have m₂ : Measurable F₂ := Measurable.of_eval fun b => measurable_pi_apply _
  have h₁ : (Measure.pi μ).map (fun x => x a) = P₁.map F₁ := by
    rw [show (fun x : σ → α => x a) = (F₁ ∘ Prod.fst) ∘ Φ from rfl,
      ← Measure.map_map (m₁.comp measurable_fst) Φ.measurable, hΦ.map_eq,
      ← Measure.map_map m₁ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h₂ : (Measure.pi μ).map (fun x b => x (e b)) = P₂.map F₂ := by
    rw [show (fun (x : σ → α) b => x (e b)) = (F₂ ∘ Prod.snd) ∘ Φ from rfl,
      ← Measure.map_map (m₂.comp measurable_snd) Φ.measurable, hΦ.map_eq,
      ← Measure.map_map m₂ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [show (fun x : σ → α => (x a, fun b => x (e b))) = Prod.map F₁ F₂ ∘ Φ from rfl,
    ← Measure.map_map (m₁.prodMap m₂) Φ.measurable, hΦ.map_eq, h₁, h₂,
    Measure.map_prod_map _ _ m₁ m₂]

theorem w592048 (ν : τ → Measure α) [∀ b, IsProbabilityMeasure (ν b)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun c => Sum.elim c.1 c.2) = Measure.pi (Sum.elim μ ν) := by
  have : ∀ i, IsProbabilityMeasure (Sum.elim μ ν i) := by
    rintro (i | i)
    · exact inferInstanceAs (IsProbabilityMeasure (μ i))
    · exact inferInstanceAs (IsProbabilityMeasure (ν i))
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun c : (σ → α) × (τ → α) => Sum.elim c.1 c.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with i | i
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  have : (fun c : (σ → α) × (τ → α) => Sum.elim c.1 c.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun a => s (.inl a)) ×ˢ Set.univ.pi fun b => s (.inr b) := by
    ext c; simp [Sum.forall]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), this, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type]
  rfl

theorem w072918 (ν : Measure α) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi μ)).map (fun c (o : Option σ) => o.elim c.1 c.2) =
      Measure.pi fun o : Option σ => o.elim ν μ := by
  have : ∀ o : Option σ, IsProbabilityMeasure (o.elim ν μ) := by
    rintro (_ | a)
    · exact inferInstanceAs (IsProbabilityMeasure ν)
    · exact inferInstanceAs (IsProbabilityMeasure (μ a))
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun c : α × (σ → α) => fun o : Option σ => o.elim c.1 c.2 := by
    refine measurable_pi_iff.2 fun o => ?_
    rcases o with _ | a
    · exact measurable_fst
    · exact (measurable_pi_apply a).comp measurable_snd
  have : (fun c : α × (σ → α) => fun o : Option σ => o.elim c.1 c.2) ⁻¹' Set.univ.pi s =
      s none ×ˢ Set.univ.pi fun a => s (some a) := by
    ext c; simp [Option.forall]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), this, Measure.prod_prod, Measure.pi_pi,
    Fintype.prod_option]
  rfl

theorem w184178 (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Unit => ν).map (fun x => x ()) = ν := by
  exact (measurePreserving_funUnique ν Unit).map_eq

theorem w969044 (ν : Measure α) [IsProbabilityMeasure ν] :
    ν.map (fun x (_ : Unit) => x) = Measure.pi fun _ : Unit => ν :=
  (measurePreserving_funUnique ν Unit).symm.map_eq
end Pi

section Box
noncomputable def box (z : ℝ) : Finset ℤ := Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋

theorem w839673 (z : ℝ) : 0 ∈ box z := by
  have h : (0 : ℤ) ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le
  simp [box, h]

theorem v936090 {z : ℝ} {x : ℤ} : x ∈ box z ↔ |(x : ℝ)| ≤ Real.exp z := by
  rw [box, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

theorem w038145 (z : ℝ) : w631431 z = uniformOn (box z : Set ℤ) := by
  simp only [w631431, box, Finset.coe_Icc]

theorem w113024 (z : ℝ) : IsProbabilityMeasure (w631431 z) := by
  rw [w038145]
  exact isProbabilityMeasure_uniformOn (box z).finite_toSet ⟨0, w839673 z⟩

theorem w851286 (z : ℝ) (x : ℤ) :
    w631431 z {x} = if x ∈ box z then ((box z).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [w038145, uniformOn, cond_apply (box z).finite_toSet.measurableSet,
    Measure.count_apply_finset]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h), Measure.count_singleton, mul_one]
  · rw [Set.inter_singleton_eq_empty.2 (by simpa using h), measure_empty, mul_zero]

theorem w933018 (z : ℝ) : w631431 z {x | Real.exp z < |(x : ℝ)|} = 0 := by
  have : (box z : Set ℤ) ∩ {x | Real.exp z < |(x : ℝ)|} = ∅ := by
    ext x; simp [v936090]
  rw [w038145, ← uniformOn_inter_self (box z).finite_toSet, this, measure_empty]

end Box

end w357961.w075803.w594725
