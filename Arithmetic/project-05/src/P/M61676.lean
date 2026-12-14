module

public import P.M98904
public import P.M43777

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w913560
open w016296
variable {R : w913560} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem w460051 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z) (l : ∀ β i, Loc (V β i)) (hi : R.w172008 Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.w098372 (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.v322820 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.w172008 (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨w957407, hz, -⟩ := w957314.1 h
  have w224538 := fun i => w080701.Loc.v361912 fun β => l β i
  refine w552288.w276738 ?_ (fun i => ((w957407 i).v908891 (w224538 i)).comp fun c => c.1 + f i c.2) l hz
  refine w945152 (IsBigO.add (w572891 h hi) (IsBigO.add (w616845 (2 * |C|)) hb)) (fun _ => w859181 _ _) ?_
  filter_upwards [w171240] with i w513829
  refine (w406372 (w957407 i) (w224538 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos w513829, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem w189246 [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.w098372 (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.v490046 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.w294322 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := w460051 (h.w905906 α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.w393140 α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.v490046 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.w456177 h₃⟩
theorem w105747 {Z₁ Z₀ : w453644} {z} {V : τ → w453644} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.w300071 z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.w045432 fun i => w514042 (w682678.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((w631431 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (w682678.map fun ω β => V β i ω))) :
    R.v322820 (w220534 u • Z₁ + Z₀) z ∧ R.w172008 (w220534 u • Z₁ + Z₀) V := by
  refine w552288.w276738 ?_ (fun i => ((l₁ i).v908891 (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine w945152 (IsBigO.add h (w302222 (hu.mono fun _ h => h.2))) (fun _ => w859181 _ _) ?_
  filter_upwards [hu] with i hu
  have := w440103 (z i) hu.1
  exact (w973018 ((l₁ i).v908891 (l₀ i)) (w080701.Loc.v361912 fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (w929085 _ hu.1))
theorem v490046.v482476 {Z : σ → w453644} {z} (h : R.v490046 Z z) : R.w265173 Z fun α => R.v115716 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.w045432 fun i => w514042 ((w631431 (z α i)).map fun x => x % (Q α i : ℤ)) (w842384 (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, w017908, w883264]
      exact isBigO_zero _ _
    · exact w945152 (w302222 (w997315 (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => w859181 _ _)
        (Eventually.of_forall fun i => w790946 _ (h1 α i))
  refine w945152 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => w859181 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (w537913 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((w059237 _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem w265173.comp {Z : σ → w453644} {t} (h : R.w265173 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.w265173 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have w660186 : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have w869464 : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have w860464 : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases w869464 α with ⟨β, rfl⟩ | hα
    · rw [w660186]
      exact h1 β i
    · simp [hα]
  have h' := h Q' w860464 (fun α => ?_) fun α => ?_
  · refine w945152 h' (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => w772196 (u := Q' α i) (by exact_mod_cast w860464 α i)
    have hle := w512642 ((w080701.Loc.v361912 fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => w842384 (Q' α i))
    rw [w141586] at hle
    simpa only [Function.comp_def, w660186] using hle
  · rcases w869464 α with ⟨β, rfl⟩ | hα
    · rw [w660186]
      exact hE β
    · rw [hα]
      exact w058786 1
  · rcases w869464 α with ⟨β, rfl⟩ | hα
    · rw [w660186]
      exact hQ β
    · exact Or.inl hα
theorem w232567 {X Y X₂ Y₂ : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) (h₂ : R.v490046 ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.v341837 Q X X₂) :
    ∃ X₃, R.v490046 ![X₃, Y] ![x, y] ∧ R.v490046 ![X₃, Y₂] ![x, y] ∧ R.v341837 Q X X₃ ∧ R.v341837 Q X₃ X₂ := by
  have w688841 : ∀ i, Loc (X i) := h.1 0
  have w369714 : ∀ i, Loc (Y i) := h.1 1
  have w226954 : ∀ i, Loc (X₂ i) := h₂.1 0
  have w558920 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.w300071 x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := w215328 l hx
  have w271016 := (w957314.1 hW).1
  have key : ∀ {A B : w453644}, R.v490046 ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) w682678) →
      R.v490046 ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : w552288 R A x fun _ : Unit => B := w572891 (hAB.w905906 0) (hAB.w393140 0 (fun _ => 1) (by simp))
    have hn := w302222 (hQ.mono fun _ h => h.2)
    have h₃ := w105747 (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (w271016 i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (w945152 (((w957314.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => w859181 _ _)
        (hQ.mono fun i hQ => w096097 (w271016 i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact w492302 h₃.1 (hAB.w905906 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have w245098 : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, w558920]
  refine ⟨_, c₁, c₂.w558811 l₃ (w925444 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine w945152 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact w327375.v419109 _
  · simp only [v341837, w245098, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact w945152 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((w245098 i ω).symm.trans hc))

section w098394
variable [DecidableEq σ] [DecidableEq τ]
theorem w104564 {Z : σ → w453644} (l : ∀ α i, Loc (Z α i)) (h : R.w212643 Z) : ∃ E, R.w648824 Z E := by
  choose E hE w745764 using fun p : ℕ × Nat.Primes =>
    w534442 (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    w945152 (w170398.1 h) (fun _ => w814336 _) (Eventually.of_forall w745764)⟩
theorem w648824.w882993 {Z : σ → w453644} {E} (h : R.w648824 Z E) (l : ∀ α i, Loc (Z α i)) : R.w212643 Z :=
  w170398.2 (w945152 h.2 (fun _ => w859181 _ _) (h.1.mono fun p hp => w199108 (fun α => l α p.1) hp))
theorem w648824.comp {Z : σ → w453644} {E} (h : R.w648824 Z E) (e : τ ↪ σ) : R.w648824 (Z ∘ e) fun p => E p ∘ e :=
  w813058 h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem w648824.smul {Z : σ → w453644} {E} (h : R.w648824 Z E) (l : ∀ α i, Loc (Z α i)) (g : w675311) :
    R.w648824 (fun α => g • Z α) fun p α => w205776 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.w205776 (g p.1), w945152 h.2 (fun _ => w814336 _) (h.1.mono fun p hp => ?_)⟩
  exact (w080701.w428642 (g p.1) ((hp.1.v908891 (w080701.Loc.v361912 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem w648824.w930962 {Z Z' : σ → w453644} {E} (h : R.w648824 Z E) (e : ∀ α, R.w327375 (Z α) (Z' α)) : R.w648824 Z' E := by
  refine ⟨h.1, w945152 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.w150986))
    (fun _ => w814336 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases w512847 : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [w512847]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, w512847⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem w648824.w381272 {Z : σ → w453644} {E} (h : R.w648824 Z E) {α γ : σ} (w713276 : α ≠ γ) {β χ : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.w648824 (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := w813058 h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => w474792 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((w266805 hβ h0).mono fun p hp => w423247 w713276 hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [w474792, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [w474792]
  · simp [w474792, hδ]
end w098394

theorem v490046.w519313 {Z : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 Z z) : R.w212643 Z := by
  have hn := (h.2.2.add (w616845 (Fintype.card σ * 2))).comp_tendsto R.w150986
  refine w170398.2 (w945152 hn (fun _ => w859181 _ _) ?_)
  filter_upwards [w553156, R.w150986.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.w150986.eventually w171240] with p hp hz w513829
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (w537913 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((w059237 _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (w790946 _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) w513829]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem w212643.comp {Z : σ → w453644} (h : R.w212643 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.w212643 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := w104564 l h
  exact (hE.comp e).w882993 fun β => l (e β)
theorem w212643.w558811 {Z Z' : σ → w453644} (h : R.w212643 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.w294322 Z Z') : R.w212643 Z' := by
  refine w170398.2 (w945152 ((IsBigO.comp_tendsto hl.symm R.w150986).add (w170398.1 h))
    (fun _ => w859181 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := w537913 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (w682678.map fun ω α => Z α p.1 ω)
  rwa [v891182 (w080701.Loc.v361912 fun α => l α p.1)] at this
theorem w212643.w381272 [DecidableEq σ] {Z : σ → w453644} (h : R.w212643 Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (w713276 : α ≠ γ) {β χ : v998482} (hβ : R.v860484 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.w212643 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := w104564 l h
  refine (hE.w381272 w713276 hβ h0).w882993 fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).v908891 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end w913560

end w357961.w075803
