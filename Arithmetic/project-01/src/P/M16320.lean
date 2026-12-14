import P.M18618
import P.M84837

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803
open w439130.E (v008408)
open w439130.E.w816080 (v987712)

namespace w148753

private theorem w560288 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem w677733 (z₁ : ℝ) :
    (w631431 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [w631431, w420807 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem w047970 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have w575353 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have w228715 : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast w575353
  have w047157 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg w228715]; linarith

theorem w439731 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    w514042 (((w631431 z₁).prod (w631431 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (w631431 z) ≤
      8 * Real.exp (-x) := by
  set p := w631431 (z - Real.log u)
  set q := w631431 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have w020529 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := w772196 (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with w800729
  set w293067 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set w246440 : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = w246440 ∘ w293067 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, w800729]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (w293067 ∘ sh)).map w246440 := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log w020529]
    exact Real.exp_le_exp.2 (by linarith)
  have w400209 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := w560288 h₂
  have w238992 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log w020529]
    exact w560288 h₁
  have w303042 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans w400209
  have w354342 : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log w020529]
  have hA : w514042 ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := w985434 p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v w573381 => ?_
    · rw [hq, w677733, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at w573381
      refine (w966531 _ _).trans ?_
      rw [w354342, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := w047970 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have w807126 : (p.prod q).map w293067 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      w514042 ((p.prod q).map (w293067 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← w807126]
    exact (w095889 _ _ w293067).trans hA
  have := w440103 z hu1
  have hC : w514042 (p.prod (q.map fun y => y % (u : ℤ))) (w061728 z u) ≤ 2 * Real.exp (-x) := by
    refine (w030967 _ _ _ _).trans ?_
    rw [w883264, zero_add]
    refine (w790946 z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : w514042 ((w061728 z u).map w246440) (w631431 z) ≤ 2 * Real.exp (-x) := by
    refine (w929085 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (w095889 _ _ w246440).trans ((w460993 _ _ _).trans (add_le_add hB hC))
  have := w460993 (((p.prod q).map (w293067 ∘ sh)).map w246440) ((w061728 z u).map w246440) (w631431 z)
  linarith

theorem w447444 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => w631431 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((w631431 (z₁ α)).prod (w631431 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => w631431 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => w631431 (z₁ α)).prod
        (Measure.pi fun α => w631431 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [w594725.w592048]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => w631431 (z₁ α))
    (fun α => w631431 (z α - Real.log u))).map_eq
  have w694113 := Measure.pi_map_pi (μ := fun α => (w631431 (z₁ α)).prod (w631431 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← w694113]
  rfl

end w148753

open w148753 in
theorem w136496 : w635650 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (v008408 Z) := by
    unfold v008408
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).v908891 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have w451795 : v008408 (v987712 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (v008408 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold v008408
    rw [Measure.map_map Measurable.of_discrete (w628370 hc.1)]
    rfl
  have h0 := (w095889 _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (w721772 _ (fun α => w631431 (z α))).trans
    (Finset.sum_le_sum fun α _ => w439731 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← w447444] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [w451795]
  have h2 := w460993 ((v008408 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => w631431 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => w631431 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end w439130.w906888.w682013
