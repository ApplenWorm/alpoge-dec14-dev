module

public import P.M74467

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w016296
open w913560

theorem w945152 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have w741467 : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact w741467.trans ha

variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem w616845 (C : ℝ) : R.w045432 fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, w045432] using this

theorem w171240 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop w508728 0

theorem w302222 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.w045432 fun i => 2 * u i / Real.exp (z i) := by
  apply w945152 (w616845 2) (fun i => by positivity)
  filter_upwards [hu, w171240] with i hi w513829
  rw [div_le_div_iff₀ (Real.exp_pos _) w513829]
  nlinarith

theorem v891182 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : w131897 → α}
    (l : Loc Z) (f : α → β) : (w682678.map Z).map f = w682678.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (w208564 l)]
  rfl

theorem w512642 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : w131897 → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    w514042 (w682678.map fun ω => f (Z ω)) (p.map f) ≤ w514042 (w682678.map Z) p := by
  have := w095889 (w682678.map Z) p f
  rwa [v891182 l] at this

theorem w634907 {Z : w131897 → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    w514042 (w682678.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = w514042 (w682678.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := w512642 l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := w512642 (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem w957314 {Z : w453644} {z} : R.v322820 Z z ↔
    (∀ i, Loc (Z i)) ∧ R.w300071 z ∧ R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [w634907 (l () _)] using h
  · simpa only [w634907 (l _)] using h

def w552288 (R : w913560) (Z : w453644) (z : ℕ → ℝ) (V : τ → w453644) : Prop :=
  R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, fun β => V β i ω)) ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω))

theorem w572891 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (hi : R.w172008 Z V) : w552288 R Z z V := by
  have hs := (w957314.1 h).2.2
  apply w945152 (hi.add hs) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  set w863079 := w682678.map fun ω β => V β i ω
  have step := w460993 (w682678.map fun ω => (Z i ω, fun β => V β i ω)) ((w682678.map (Z i)).prod w863079)
    ((w631431 (z i)).prod w863079)
  have w728137 : w514042 ((w682678.map (Z i)).prod w863079) ((w631431 (z i)).prod w863079) ≤ w514042 (w682678.map (Z i)) (w631431 (z i)) := by
    simpa using w030967 (w682678.map (Z i)) (w631431 (z i)) w863079 w863079
  exact step.trans (add_le_add le_rfl w728137)

theorem w552288.w276738 {Z : w453644} {z} {V : τ → w453644} (h : w552288 R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.w300071 z) : R.v322820 Z z ∧ R.w172008 Z V := by
  have w512847 : R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i)) := by
    apply w945152 h (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
    have hf := w512642 ((l i).v908891 (w080701.Loc.v361912 fun β => l' β i)) Prod.fst
      ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨w957314.2 ⟨l, hz, w512847⟩, ?_⟩
  apply w945152 (h.add w512847) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  set w863079 := w682678.map fun ω β => V β i ω
  have step := w460993 (w682678.map fun ω => (Z i ω, fun β => V β i ω)) ((w631431 (z i)).prod w863079)
    ((w682678.map (Z i)).prod w863079)
  have w728137 : w514042 ((w631431 (z i)).prod w863079) ((w682678.map (Z i)).prod w863079) ≤ w514042 (w682678.map (Z i)) (w631431 (z i)) := by
    rw [w215416 (w682678.map (Z i))]
    simpa using w030967 (w631431 (z i)) (w682678.map (Z i)) w863079 w863079
  exact step.trans (add_le_add le_rfl w728137)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem w406372 {Z : w131897 → ℤ} {V : w131897 → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    w514042 (w682678.map fun ω => (Z ω + f (V ω), V ω)) ((w631431 z).prod (w682678.map V)) ≤
      w514042 (w682678.map fun ω => (Z ω, V ω)) ((w631431 z).prod (w682678.map V)) +
        (2 * |N| / Real.exp z + w682678.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have w623877 := w512642 (l.v908891 l') g ((w631431 z).prod (w682678.map V))
  have w522194 : w514042 (((w631431 z).prod (w682678.map V)).map g) ((w631431 z).prod (w682678.map V)) ≤
      2 * |N| / Real.exp z + w682678.real {ω | N < |(f (V ω) : ℝ)|} := by
    have w046396 : ∀ v ∉ {v | N < |(f v : ℝ)|}, w514042 ((w631431 z).map fun x => x + f v) (w631431 z) ≤ 2 * |N| / Real.exp z := by
      intro v w573381
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 w573381) (le_abs_self N)
      calc _ ≤ _ := w966531 z (f v)
        _ ≤ _ := by gcongr
    refine (w985434 (w631431 z) (w631431 z) (w682678.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) w046396).trans (le_of_eq ?_)
    rw [map_measureReal_apply (w208564 l') MeasurableSet.of_discrete]
    rfl
  exact (w460993 _ _ _).trans (add_le_add w623877 w522194)

theorem w973018 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : w131897 → α} {V : w131897 → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    w514042 (w682678.map fun ω => (f (Z ω), V ω)) (p'.prod (w682678.map V)) ≤
      w514042 (w682678.map fun ω => (Z ω, V ω)) (p.prod (w682678.map V)) + w514042 (p.map f) p' := by
  have w623877 := w512642 (l.v908891 l') (Prod.map f id) (p.prod (w682678.map V))
  have w522194 : w514042 ((p.prod (w682678.map V)).map (Prod.map f id)) (p'.prod (w682678.map V)) ≤ w514042 (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using w030967 (p.map f) p' (w682678.map V) (w682678.map V)
  exact (w460993 _ _ _).trans (add_le_add w623877 w522194)

theorem w096097 {W X : w131897 → ℤ} {V : w131897 → β} (w271016 : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) w682678) :
    w514042 (w682678.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((w061728 x Q).prod (w682678.map V)) ≤
      (w514042 (w682678.map W) (w631431 x) + 2 * Q / Real.exp x) +
        (w514042 (w682678.map fun ω => (X ω, V ω)) ((w631431 x).prod (w682678.map V)) + 2 * Q / Real.exp x) := by
  have := w772196 (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := w271016.comp (· / (Q : ℤ))
  have w797567 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).v908891 l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) w682678 :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have w812489 := w512642 (lq.v908891 w797567) MeasurableEquiv.prodAssoc.symm
    ((w631431 (x - Real.log Q)).prod ((w842384 Q).prod (w682678.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at w812489
  apply w812489.trans
  rw [show w682678.map (w080701.v908891 _ _) = _ from hind.map_prod_eq_prod_map_map (w208564 lq).aemeasurable
    (w208564 w797567).aemeasurable]
  apply (w030967 _ _ _ _).trans
  apply add_le_add
  · exact (w460993 _ _ _).trans (add_le_add (w512642 w271016 (· / (Q : ℤ)) _) (w433764 x hQ))
  · exact (w973018 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (w790946 x hQ))
end Index

theorem w492302 {X Y : w453644} {x y} (hX : R.v322820 X x) (hY : R.v322820 Y y) (h : R.w172008 X fun _ : Unit => Y) :
    R.v490046 ![X, Y] ![x, y] := by
  have hc := (v490046.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end w357961.w075803.w016296
