module

public import P.M74467

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w016296
open w913560

theorem w945152 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem w616845 (C : ℝ) : R.w045432 fun i => C / R.J i := by
  simpa only [mul_one_div, w045432] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem w171240 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := w508728.eventually_gt_atTop 0

theorem w302222 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.w045432 fun i => 2 * u i / Real.exp (z i) := by
  refine w945152 (w616845 2) (fun i => by positivity) ?_
  filter_upwards [hu, w171240] with i h w513829
  rw [div_le_div_iff₀ (Real.exp_pos _) w513829]
  linarith

theorem v891182 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : w131897 → α}
    (l : Loc Z) (f : α → β) : (w682678.map Z).map f = w682678.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (w208564 l)

theorem w512642 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : w131897 → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    w514042 (w682678.map fun ω => f (Z ω)) (p.map f) ≤ w514042 (w682678.map Z) p := by
  rw [← v891182 l]
  exact w095889 _ _ _

theorem w634907 {Z : w131897 → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    w514042 (w682678.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = w514042 (w682678.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := w512642 l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := w512642 (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem w957314 {Z : w453644} {z} : R.v322820 Z z ↔
    (∀ i, Loc (Z i)) ∧ R.w300071 z ∧ R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [w634907 (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [w634907 (l _)] using h⟩

def w552288 (R : w913560) (Z : w453644) (z : ℕ → ℝ) (V : τ → w453644) : Prop :=
  R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, fun β => V β i ω)) ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω))

theorem w572891 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (hi : R.w172008 Z V) : w552288 R Z z V := by
  refine w945152 (hi.add (w957314.1 h).2.2) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  refine (w460993 _ ((w682678.map (Z i)).prod (w682678.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using w030967 (w682678.map (Z i)) (w631431 (z i)) (w682678.map fun ω β => V β i ω) (w682678.map fun ω β => V β i ω)

theorem w552288.w276738 {Z : w453644} {z} {V : τ → w453644} (h : w552288 R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.w300071 z) : R.v322820 Z z ∧ R.w172008 Z V := by
  have h₁ : R.w045432 fun i => w514042 (w682678.map (Z i)) (w631431 (z i)) := by
    refine w945152 h (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
    have := w512642 ((l i).v908891 (w080701.Loc.v361912 fun β => l' β i)) Prod.fst
      ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨w957314.2 ⟨l, hz, h₁⟩,
    w945152 (IsBigO.add h h₁) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (w460993 _ ((w631431 (z i)).prod (w682678.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [w215416 (w682678.map (Z i))]
  simpa using w030967 (w631431 (z i)) (w682678.map (Z i)) (w682678.map fun ω β => V β i ω) (w682678.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem w406372 {Z : w131897 → ℤ} {V : w131897 → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    w514042 (w682678.map fun ω => (Z ω + f (V ω), V ω)) ((w631431 z).prod (w682678.map V)) ≤
      w514042 (w682678.map fun ω => (Z ω, V ω)) ((w631431 z).prod (w682678.map V)) +
        (2 * |N| / Real.exp z + w682678.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (w460993 _ _ _).trans (add_le_add
    (w512642 (l.v908891 l') (fun c => (c.1 + f c.2, c.2)) ((w631431 z).prod (w682678.map V))) ?_)
  refine (w985434 (w631431 z) (w631431 z) (w682678.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v w573381 => ?_).trans ?_
  · refine (w966531 z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 w573381).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (w208564 l') MeasurableSet.of_discrete]
    rfl

theorem w973018 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : w131897 → α} {V : w131897 → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    w514042 (w682678.map fun ω => (f (Z ω), V ω)) (p'.prod (w682678.map V)) ≤
      w514042 (w682678.map fun ω => (Z ω, V ω)) (p.prod (w682678.map V)) + w514042 (p.map f) p' := by
  refine (w460993 _ _ _).trans (add_le_add (w512642 (l.v908891 l') (Prod.map f id) (p.prod (w682678.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using w030967 (p.map f) p' (w682678.map V) (w682678.map V)

theorem w096097 {W X : w131897 → ℤ} {V : w131897 → β} (w271016 : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) w682678) :
    w514042 (w682678.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((w061728 x Q).prod (w682678.map V)) ≤
      (w514042 (w682678.map W) (w631431 x) + 2 * Q / Real.exp x) +
        (w514042 (w682678.map fun ω => (X ω, V ω)) ((w631431 x).prod (w682678.map V)) + 2 * Q / Real.exp x) := by
  have := w772196 (u := Q) (by exact_mod_cast hQ)
  have w009588 : Loc fun ω => W ω / (Q : ℤ) := w271016.comp (· / (Q : ℤ))
  have w240906 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).v908891 l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) w682678 :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := w512642 (w009588.v908891 w240906) MeasurableEquiv.prodAssoc.symm
    ((w631431 (x - Real.log Q)).prod ((w842384 Q).prod (w682678.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show w682678.map (w080701.v908891 _ _) = _ from hi'.map_prod_eq_prod_map_map (w208564 w009588).aemeasurable
    (w208564 w240906).aemeasurable]
  refine (w030967 _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (w460993 _ _ _).trans (add_le_add (w512642 w271016 (· / (Q : ℤ)) _) (w433764 x hQ))
  · exact (w973018 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (w790946 x hQ))
end Index

theorem w492302 {X Y : w453644} {x y} (hX : R.v322820 X x) (hY : R.v322820 Y y) (h : R.w172008 X fun _ : Unit => Y) :
    R.v490046 ![X, Y] ![x, y] := by
  have := (v490046.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end w357961.w075803.w016296
