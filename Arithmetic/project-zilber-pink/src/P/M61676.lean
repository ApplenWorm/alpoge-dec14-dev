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
theorem w460051 {Z : w453644} {z} {V : τ → w453644} (h : R.v322820 Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.w172008 Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.w098372 (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.v322820 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.w172008 (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := w957314.1 h
  have w224538 : ∀ i, Loc fun ω β => V β i ω := fun i => w080701.Loc.v361912 fun β => l β i
  refine w552288.w276738 (w945152 (w045432.add (w572891 h hi)
    (w045432.add (w616845 (2 * |C|)) hC)) (fun _ => w859181 _ _) ?_)
    (fun i => ((l₀ i).v908891 (w224538 i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [w171240] with i w513829
  refine (w406372 (l₀ i) (w224538 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos w513829]
  congr 2
  field_simp

theorem w189246 [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.w098372 (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.v490046 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.w294322 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := w460051 (V := Z ∘ e) (h.w905906 α) (fun β => h.1 (e β))
    (h.w393140 α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.v490046 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.w456177 hc⟩

theorem w105747 {Z₁ Z₀ : w453644} {z} {V : τ → w453644} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.w300071 z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.w045432 fun i => w514042 (w682678.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((w631431 (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (w682678.map fun ω β => V β i ω))) :
    R.v322820 (w220534 u • Z₁ + Z₀) z ∧ R.w172008 (w220534 u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).v908891 (l₀ i)
  refine w552288.w276738 (w945152 (w045432.add h (w302222 (hu.mono fun i hi => hi.2)))
    (fun _ => w859181 _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := w440103 (z i) hi.1
  exact (w973018 (l₂ i) (w080701.Loc.v361912 fun β => l β i) (w061728 (z i) (u i)) (w631431 (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (w929085 (z i) hi.1))

theorem v490046.v482476 {Z : σ → w453644} {z} (h : R.v490046 Z z) : R.w265173 Z fun α => R.v115716 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.w045432 fun i =>
      w514042 ((w631431 (z α i)).map fun x => x % (Q α i : ℤ)) (w842384 (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact w939843.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, w017908, w883264])
    · exact (w302222 (w997315 (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => w859181 _ _) fun i => w790946 _ (h1 α i)
  exact (h.2.2.add (w045432.v078602 hα)).mono (fun _ => w859181 _ _) fun i =>
    (w537913 (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (w059237 _ _ (h1 · i)))

theorem w265173.comp {Z : σ → w453644} {t} (h : R.w265173 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.w265173 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have w860464 := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ w860464 (ext (fun _ q => R.v860484 (w220534 q)) hE fun _ => R.w058786 1)
    (ext (fun α q => q = 1 ∨ R.v115716 (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => w859181 _ _) fun i => ?_
  have := fun α => w772196 (u := Function.extend e Q 1 α i) (by exact_mod_cast w860464 α i)
  have h' := w512642
    (w080701.Loc.v361912 fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => w842384 (Function.extend e Q 1 α i))
  rw [w141586] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem w023151 {X Y W : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) (hW : R.v322820 W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) w682678) :
    R.v490046 ![w220534 Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : w552288 R X x fun _ : Unit => Y :=
    w572891 (h.w905906 0) (h.w393140 0 (fun _ => 1) (by decide))
  have hd := w302222 (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := w105747 (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (w945152 ((hW.w477081.add hd).add (w045432.add hj hd)) (fun _ => w859181 _ _)
      (hQ.mono fun i hq =>
        w096097 (hW.1 () i) (h.1 0 i) (w080701.Loc.v361912 fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact w492302 h₁ (h.w905906 1) h₂

theorem w232567 {X Y X₂ Y₂ : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y])
    (h₂ : R.v490046 ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.v341837 Q X X₂) :
    ∃ X₃, R.v490046 ![X₃, Y] ![x, y] ∧ R.v490046 ![X₃, Y₂] ![x, y] ∧ R.v341837 Q X X₃ ∧
      R.v341837 Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := w215328 (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := w023151 h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := w023151 h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (w220534 Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.w558811 ?l (w925444 c₂.1 ?l fun α => ?_),
    w045432.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    w045432.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [w045432.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), w327375.v419109 _]

section w098394
variable [DecidableEq σ] [DecidableEq τ]
theorem w104564 {Z : σ → w453644} (l : ∀ α i, Loc (Z α i)) (h : R.w212643 Z) :
    ∃ E, R.w648824 Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    w534442 (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, w945152 (w170398.1 h)
    (fun _ => w814336 _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem w648824.w882993 {Z : σ → w453644} {E} (h : R.w648824 Z E) (l : ∀ α i, Loc (Z α i)) :
    R.w212643 Z :=
  w170398.2 (w945152 h.2 (fun _ => w859181 _ _)
    (h.1.mono fun p hp => w199108 (fun α => l α p.1) hp))

theorem w648824.comp {Z : σ → w453644} {E} (h : R.w648824 Z E) (e : τ ↪ σ) :
    R.w648824 (Z ∘ e) fun p => E p ∘ e :=
  w813058 h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem w648824.smul {Z : σ → w453644} {E} (h : R.w648824 Z E) (l : ∀ α i, Loc (Z α i)) (g : w675311) :
    R.w648824 (fun α => g • Z α) fun p α => w205776 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.w205776 (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (w080701.w428642 (g p.1) ((hp.1.v908891 (w080701.Loc.v361912 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem w648824.w930962 {Z Z' : σ → w453644} {E} (h : R.w648824 Z E) (e : ∀ α, R.w327375 (Z α) (Z' α)) :
    R.w648824 Z' E := by
  refine ⟨h.1, w945152 (h.2.add ((w045432.v078602 e).comp_tendsto R.w150986)) (fun _ => w814336 _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem w648824.w381272 {Z : σ → w453644} {E} (h : R.w648824 Z E) {α γ : σ} (w713276 : α ≠ γ) {β χ : v998482}
    (hβ : R.v860484 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.w648824 (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := w813058 (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => w474792 α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((w266805 hβ h0).mono fun p hp => w423247 w713276 hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [w474792, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [w474792, hδ]

end w098394

theorem v490046.w519313 {Z : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 Z z) : R.w212643 Z := by
  refine w170398.2 (w945152 ((h.2.2.add (w045432.v078602 fun (_ : σ) => w616845 2)).comp_tendsto
    R.w150986) (fun _ => w859181 _ _) ?_)
  filter_upwards [w553156, R.w150986.eventually w171240,
    eventually_all.2 fun α => R.w150986.eventually (h.2.1 α).1] with p hq w513829 hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (w537913 (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((w059237 (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (w790946 _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) w513829).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem w212643.comp {Z : σ → w453644} (h : R.w212643 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.w212643 (Z ∘ e) := by
  refine w945152 h (fun _ => w859181 _ _) ?_
  filter_upwards [w877641] with p hp
  have := w772196 (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := w512642 (w080701.Loc.v361912 fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => w842384 ((p.2 : ℤ) ^ R.n))
  rwa [w141586] at h'

theorem w212643.w558811 {Z Z' : σ → w453644} (h : R.w212643 Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.w294322 Z Z') : R.w212643 Z' := by
  refine w945152 ((IsBigO.comp_tendsto hl.symm R.w887457).add h) (fun _ => w859181 _ _) ?_
  filter_upwards [w877641] with p hp
  have := w772196 (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := w512642 (w080701.Loc.v361912 (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (w682678.map fun ω α => Z α p.1 ω)
  rw [v891182 (w080701.Loc.v361912 (l · p.1))] at h'
  exact (w460993 _ _ _).trans (add_le_add h' le_rfl)

theorem w212643.w381272 [DecidableEq σ] {Z : σ → w453644} (h : R.w212643 Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (w713276 : α ≠ γ) {β χ : v998482} (hβ : R.v860484 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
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
