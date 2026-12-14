module

public import P.M98568

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

export w357961.w080701 (w131897 w682678 Loc v780494 w369767 Indep w205776)
abbrev w354531 := w357961.w354531 v642603
noncomputable def w514042 {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def w631431 (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure w913560 where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  w513829 : Tendsto J atTop atTop
  n : ℕ

noncomputable def w913560.P₀ (R : w913560) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def w913560.w195082 (R : w913560) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev w453644 := ℕ → w131897 → ℤ
abbrev w675311 := ℕ → w354531
abbrev v998482 := ℕ → ℤ

@[simp] theorem w908549 (u : v998482) (Z : w453644) (i : ℕ) (ω : w131897) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction w675311 w453644 where
  smul g Z i := w205776 (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev w220534 (u : ℕ → ℕ) : v998482 := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace w913560
variable (R : w913560)

noncomputable def v054060 (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def w045432 (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def w327375 (Z Z' : w453644) : Prop := R.w045432 fun i => w682678.real {ω | Z i ω ≠ Z' i ω}
def w294322 {σ : Type} [Fintype σ] (Z Z' : σ → w453644) : Prop :=
  R.w045432 fun i => w514042 (w682678.map fun ω α => Z α i ω) (w682678.map fun ω α => Z' α i ω)
noncomputable def v115716 (z : ℕ → ℝ) : ℝ := R.v054060 fun i => z i / R.J i
def w300071 (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.w195082 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def v490046 {σ : Type} [Fintype σ] (Z : σ → w453644) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.w300071 (z α)) ∧
    R.w045432 fun i => w514042 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i))
def v322820 (Z : w453644) (z : ℕ → ℝ) : Prop := R.v490046 (fun _ : Unit => Z) fun _ => z
def w733192 {σ : Type} [Fintype σ] (Z : σ → w453644) (Q : σ → ℕ → ℕ) : Prop :=
  R.w045432 fun i => w514042 (w682678.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def v860484 (u : v998482) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def w098372 (Y : w453644) (N : ℕ → ℝ) : Prop := R.w045432 fun i => w682678.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def w247121 (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def v467792 (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.w247121 i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.w247121 i).card
theorem w413111 : Tendsto (R.v467792 Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  have h0 : R.v467792 Set.univ = fun _ => 0 := by
    funext i
    simp [v467792]
  rw [h0]
  exact tendsto_const_nhds
theorem w993454 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.v467792 A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.v467792 B) (R.U : Filter ℕ) (𝓝 0) := by
  have hle : ∀ i, R.v467792 B i ≤ R.v467792 A i := by
    intro i
    have hfin : ({P | P ∈ R.w247121 i ∧ (i, P) ∉ A} : Set ℕ).Finite :=
      (R.w247121 i).finite_toSet.subset fun P hP => hP.1
    have hsub : ({P | P ∈ R.w247121 i ∧ (i, P) ∉ B} : Set ℕ) ⊆ {P | P ∈ R.w247121 i ∧ (i, P) ∉ A} :=
      fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩
    unfold v467792
    gcongr
  exact squeeze_zero (fun i => by unfold v467792; positivity) hle h
theorem w016274 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.v467792 A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.v467792 B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.v467792 (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  have hsum : Tendsto (fun i => R.v467792 A i + R.v467792 B i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using h.add h'
  apply squeeze_zero (fun i => by unfold v467792; positivity) _ hsum
  intro i
  have hunion : ({P | P ∈ R.w247121 i ∧ (i, P) ∉ A ∩ B} : Set ℕ) ⊆
      {P | P ∈ R.w247121 i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.w247121 i ∧ (i, P) ∉ B} := by
    rintro P ⟨hw, hAB⟩
    by_cases hA : (i, P) ∈ A
    · exact Or.inr ⟨hw, fun hB => hAB ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hw, hA⟩
  have hfin : ({P | P ∈ R.w247121 i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.w247121 i ∧ (i, P) ∉ B} : Set ℕ).Finite :=
    (R.w247121 i).finite_toSet.subset fun P hP => hP.elim (fun h => h.1) (fun h => h.1)
  have hcard : (({P | P ∈ R.w247121 i ∧ (i, P) ∉ A ∩ B} : Set ℕ).ncard : ℝ) ≤
      ({P | P ∈ R.w247121 i ∧ (i, P) ∉ A} : Set ℕ).ncard + ({P | P ∈ R.w247121 i ∧ (i, P) ∉ B} : Set ℕ).ncard := by
    exact_mod_cast (Set.ncard_le_ncard hunion hfin).trans (Set.ncard_union_le _ _)
  unfold v467792
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
def w072617 : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.v467792 A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.w413111
  sets_of_superset := R.w993454
  inter_sets := R.w016274
def w113581 : Filter (ℕ × Nat.Primes) := R.w072617.comap fun p => (p.1, p.2.1)
def w212643 {σ : Type} [Fintype σ] (Z : σ → w453644) : Prop :=
  (fun p : ℕ × ℕ => w514042 (w682678.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.w072617]
    fun p => 1 / R.J p.1

def w172008 {τ : Type} [Fintype τ] (Z : w453644) (V : τ → w453644) : Prop :=
  R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, fun β => V β i ω)) ((w682678.map (Z i)).prod (w682678.map fun ω β => V β i ω))
def v341837 (Q : ℕ → ℕ) (Z Z' : w453644) : Prop := R.w045432 fun i => w682678.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def w265173 {σ : Type} [Fintype σ] (Z : σ → w453644) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.v860484 (w220534 (Q α))) →
    (∀ α, Q α = 1 ∨ R.v115716 (fun i => Real.log (Q α i)) < t α) → R.w733192 Z Q
def w648824 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644)
    (E : ∀ p : ℕ × Nat.Primes, σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => v780494 fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.w113581]
      fun p => 1 / R.J p.1

def w686907 {ι : Type} (H : ι → Set w675311) : Prop :=
  ∃ (g : w675311) (I : ι → ℕ → Finset v642603), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : w354531).1 ω m = ω m}
end w913560

end w357961.w075803
