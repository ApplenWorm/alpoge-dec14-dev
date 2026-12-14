module

public import P.M61676
import P.M66599

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace w357961.w075803.w150153

section w206673
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem w423535 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : w514042 (p.map f) q ≤ ε) (h' : w514042 (q.map g) r ≤ ε') : w514042 (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := w095889 (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (w460993 _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem w049059 {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, w420807 hA,
    w420807 (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem w602485 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    w514042 ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ w514042 (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using w030967 (p.map f) p' q q

theorem w917529 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    w514042 ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ w514042 (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using w030967 p p (q.map f) q'

theorem w716593 (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end w206673

theorem w753645 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (w842384 Q).map (fun r => (a * r + m) % Q) = w842384 Q := by
  have w307765 : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ w307765.ne', Int.emod_lt_of_pos _ w307765⟩
  rw [w842384, w049059 (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem w502805 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    w514042 (p.map fun x => (m - x) % Q) (w842384 Q) ≤ w514042 (p.map fun x => x % Q) (w842384 Q) := by
  have := w772196 hQ
  have h := w423535 (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (w514042 · _) (w753645 hQ (a := -1) isCoprime_one_right.neg_right m)).trans (w883264 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem w647402 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    w514042 ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((w842384 Q).prod (w842384 Q')) ≤
      w514042 (p.map fun x => x % Q) (w842384 Q) + w514042 (q.map fun x => x % Q') (w842384 Q') := by
  have := w772196 hQ
  have := w772196 hQ'
  have h₀ : w514042 ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, w883264]
  have h₁ := w985434 q (w842384 Q') p (fun v x => (g v - x) % Q') ∅ (w859181 _ _)
    fun v _ => w502805 q hQ' (g v)
  have h₂ : w514042 (((w842384 Q').prod p).map Prod.swap) (p.prod (w842384 Q')) ≤ 0 := by rw [Measure.prod_swap, w883264]
  have h := w423535 (w423535 (w423535 h₀ h₁) h₂) (w602485 p (w842384 Q) (w842384 Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem w632556 {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (w573381 : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem w006919 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    w514042 (((w631431 x).prod (w631431 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((w631431 (x + Real.log c)).prod (w631431 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := w772196 hc1
  have h₁ := w985434 (w631431 x) (w631431 x) (w631431 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v w573381 =>
      (w966531 x _).trans (by gcongr; exact w632556 hc (not_lt.1 w573381))
  rw [measureReal_def, w594725.w933018, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (w917529 (w631431 x) (w631431 y) (w061728 y c) _).trans (w090853 y hc)
  have h₃ : w514042 (((w631431 x).prod (w061728 y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((w631431 x).prod (w061728 y c)) ≤ 0 := by
    refine (w917529 _ _ _ _).trans ((w917529 _ _ _ _).trans ?_)
    rw [w753645 hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), w883264]
  have h₄ : w514042 (((w631431 x).prod (w061728 y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((w061728 (x + Real.log c) c).prod (w631431 (y - Real.log c))) ≤ 0 := by
    rw [w716593, w061728, add_sub_cancel_right, w883264]
  have h₅ := (w602485 _ _ (w631431 (y - Real.log c)) _).trans (w929085 (x + Real.log c) hc)
  have h := w423535 (w423535 (w423535 (w423535 h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem w564441 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    w514042 (((w631431 x).prod (w631431 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (w631431 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : w514042 (((w631431 (x + Real.log c)).prod (w631431 (y - Real.log c))).map Prod.fst)
      (w631431 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, w883264]
  simpa only [add_zero] using w423535 (w006919 x y hc hac) h₁

theorem w129250 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    w514042 (((w631431 x).prod (w631431 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((w842384 Q).prod (w842384 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (w514042 ((w631431 (x + Real.log u)).map fun t => t % Q) (w842384 Q) +
          w514042 ((w631431 (y - Real.log u)).map fun t => t % Q') (w842384 Q')) := by
  have := w772196 hQ
  have := w772196 hQ'
  have h := w423535 (w006919 x y hu (Nat.coprime_one_left u)) (w647402 _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section w198344
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def v569708 (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem w082828 (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      v569708 = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : v569708 ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [v569708, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem w396073 (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    w514042 ((Measure.pi μ).map fun v =>
             v569708 (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, w514042 (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, w514042 ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := w095889
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) v569708
  rw [w082828, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← w082828 μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (w030967 _ _ _ _).trans (add_le_add (w721772 _ _) (w721772 _ _))
end w198344

end w357961.w075803.w150153
