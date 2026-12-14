module

public import P.M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w046331
open w913560 w016296

variable {R : w913560} {σ : Type} [Fintype σ] [DecidableEq σ]

def w029514 (Q : ℕ → ℕ) (T X : w453644) : w453644 := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem w723067 (Q : ℕ → ℕ) {T X : w453644} (w864910 : ∀ i, Loc (T i)) (w688841 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (w029514 Q T X i) :=
  ((w864910 i).v908891 (w688841 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem w119356 (Q : ℕ → ℕ) (T X : w453644) (i ω) : X i ω ≡ w029514 Q T X i ω [ZMOD Q i] := by
  simp [w029514, Int.ModEq]

theorem w889415 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X₂ X) (T : w453644) : R.v341837 Q X₂ (w029514 Q T X) :=
  w045432.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (w119356 Q T X i ω))

theorem w424070 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X₂ X) (T : w453644) :
    R.w327375 (w029514 Q T X₂) (w029514 Q T X) :=
  w045432.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem w916974 (Q : ℕ → ℕ) (X : w453644) : R.v341837 Q X X := by
  simpa [v341837] using w939843

theorem v660856 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X X₂) : R.v341837 Q X₂ X :=
  w045432.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem w021584 {Q : ℕ → ℕ} {X Y Z : w453644} (h : R.v341837 Q X Y) (h' : R.v341837 Q Y Z) : R.v341837 Q X Z := by
  refine (w045432.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem w827158 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : w131897 → ℤ} {g : w131897 → ι → ℤ} {g' : w131897 → γ}
    (h : IndepFun f g w682678) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' w682678 := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem w552881 {τ : Type} [Fintype τ] {X T : w453644} {x} {V : τ → w453644} (hX : R.v322820 X x) (hT : R.v322820 T x)
    (l : ∀ β i, Loc (V β i)) (w090455 : R.w172008 X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) w682678)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.v322820 (w029514 Q T X) x ∧ R.w172008 (w029514 Q T X) V := by
  have w864910 : ∀ i, Loc (T i) := hT.1 ()
  have w688841 : ∀ i, Loc (X i) := hX.1 ()
  have hj : w552288 R X x V := w572891 hX w090455
  have hn := w302222 (hQ.mono fun _ h => h.2)
  exact w105747 (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (w864910 i).comp (· / (Q i : ℤ))) (fun i => (w688841 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (w045432.mono' ((hT.w477081.add hn).add (w045432.add hj hn)) (Eventually.of_forall fun _ => w859181 _ _)
      (hQ.mono fun i hQ => w096097 (w864910 i) (w688841 i) (w080701.Loc.v361912 fun β => l β i) (x i) hQ.1 (hi i)))

theorem w564028 {A : σ → w453644} {z} (h : R.v490046 A z) (α : σ) {X : w453644} (hX : R.v322820 X (z α))
    (hi : R.w172008 X fun β : {β // β ≠ α} => A β) : R.v490046 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem w736173 {A : σ → w453644} {z} (h : R.v490046 A z) (α : σ) {T : w453644} (hT : R.v322820 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) w682678) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.v490046 (Function.update A α (w029514 Q T (A α))) z := by
  have h₃ := w552881 (V := fun β : {β // β ≠ α} => A β) (h.w905906 α) hT (fun β => h.1 β)
    (h.w393140 α Subtype.val fun β => β.2)
    (fun i => w827158 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact w564028 h α h₃.1 h₃.2

theorem w900528 {A : σ → w453644} {z} {α : σ} {X X' : w453644} (h : R.v490046 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.w327375 X X') : R.v490046 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.w558811 l' (w925444 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact w327375.v419109 _

omit [Fintype σ] in
theorem w993915 {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → w453644) (X : w453644) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem w791841 {A C : σ → w453644} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.v490046 (s.piecewise C A) z) {T : w453644} (hT : R.v322820 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) w682678) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : w453644} (w688841 : ∀ i, Loc (X i))
    (hX : R.v341837 Q (A α) X) :
    ∀ s ⊆ insert α t, R.v490046 (s.piecewise (Function.update C α (w029514 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases w752513 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) w682678 := fun i => by
      refine w827158 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := w736173 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase w752513, Finset.piecewise_insert, Function.update_self, w993915 out]
    exact w900528 one (w723067 Q (hT.1 ()) w688841) (w424070 hX T)
  · rw [w993915 w752513]
    exact h s (Finset.erase_eq_of_notMem w752513 ▸ hs')

theorem w700225 {Z Z₂ : σ → w453644} {z} (h : R.v490046 Z z) (h₂ : R.v490046 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.v341837 (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → w453644, (∀ α i, Loc (C α i)) ∧ (∀ α, R.v341837 (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.v490046 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.v490046 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => w916974 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, w013515, w591178, w512847, w369588⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [w013515 β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := w215328 l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) w682678 :=
      fun e i => w827158 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (w029514 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      w791841 w512847 hT (ind .inl) (hQ α) (h.1 α) (w916974 _ _),
      w791841 w369588 hT (ind .inr) (hQ α) (h.1 α) (v660856 (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact w723067 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact w013515 β
    · rw [hβ, Function.update_self]
      exact w889415 (w916974 _ _) T
    · rw [Function.update_of_ne hβ]
      exact w591178 β

end w357961.w075803.w046331
