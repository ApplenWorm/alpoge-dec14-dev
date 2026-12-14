module

public import P.M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w046331
open w913560 w016296

variable {R : w913560} {σ : Type} [Fintype σ] [DecidableEq σ]

def w029514 (Q : ℕ → ℕ) (T X : w453644) : w453644 := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem w723067 (Q : ℕ → ℕ) {T X : w453644} (w864910 : ∀ i, Loc (T i)) (w688841 : ∀ i, Loc (X i))
    (i : ℕ) : Loc (w029514 Q T X i) :=
  ((w864910 i).v908891 (w688841 i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem w119356 (Q : ℕ → ℕ) (T X : w453644) (i ω) :
    X i ω ≡ w029514 Q T X i ω [ZMOD Q i] := by
  simp [w029514, Int.ModEq]

theorem w889415 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X₂ X) (T : w453644) :
    R.v341837 Q X₂ (w029514 Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (w119356 Q T X i ω)), (·.trans (w119356 Q T X i ω).symm)⟩

theorem w424070 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X₂ X) (T : w453644) :
    R.w327375 (w029514 Q T X₂) (w029514 Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [w029514, e.eq]

theorem w916974 (Q : ℕ → ℕ) (X : w453644) : R.v341837 Q X X :=
  R.w939843.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem v660856 {Q : ℕ → ℕ} {X X₂ : w453644} (h : R.v341837 Q X X₂) : R.v341837 Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem w021584 {Q : ℕ → ℕ} {X Y Z : w453644} (h : R.v341837 Q X Y) (h' : R.v341837 Q Y Z) :
    R.v341837 Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem w827158 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : w131897 → ℤ}
    {g : w131897 → ι → ℤ} {g' : w131897 → γ} (h : IndepFun f g w682678) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' w682678 := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem w552881 {τ : Type} [Fintype τ] {X T : w453644} {x} {V : τ → w453644} (hX : R.v322820 X x)
    (hT : R.v322820 T x) (l : ∀ β i, Loc (V β i)) (w090455 : R.w172008 X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) w682678)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.v322820 (w029514 Q T X) x ∧ R.w172008 (w029514 Q T X) V := by
  have hd := w302222 (R := R) (hQ.mono fun _ h => h.2)
  have w864910 : ∀ i, Loc (T i) := hT.1 ()
  have w688841 : ∀ i, Loc (X i) := hX.1 ()
  rw [show w029514 Q T X = w220534 Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [w029514, Pi.add_apply, w908549, w220534]]
  refine w105747 (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (w864910 i).comp (· / (Q i : ℤ))) (fun i => (w688841 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.w477081.add hd).add ((w572891 hX w090455).add hd))).mono'
      (Eventually.of_forall fun _ => w859181 _ _) (hQ.mono fun i h => ?_))
  exact w096097 (w864910 i) (w688841 i) (w357961.w080701.Loc.v361912 fun β => l β i) (x i) h.1 (hi i)

theorem w564028 {A : σ → w453644} {z} (h : R.v490046 A z) (α : σ) {X : w453644}
    (hX : R.v322820 X (z α)) (hi : R.w172008 X fun β : {β // β ≠ α} => A β) :
    R.v490046 (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem w736173 {A : σ → w453644} {z} (h : R.v490046 A z) (α : σ) {T : w453644}
    (hT : R.v322820 T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) w682678) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.v490046 (Function.update A α (w029514 Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := w552881 (h.w905906 α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.w393140 α Subtype.val fun β => β.2)
    (fun i => w827158 (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact w564028 h α hs hn

theorem w900528 {A : σ → w453644} {z} {α : σ} {X X' : w453644}
    (h : R.v490046 (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.w327375 X X') :
    R.v490046 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.w558811 l' (w925444 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using w327375.v419109 (R := R) (A β)

omit [Fintype σ] in
theorem w993915 {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → w453644)
    (X : w453644) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem w791841 {A C : σ → w453644} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.v490046 (s.piecewise C A) z) {T : w453644} (hT : R.v322820 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) w682678) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : w453644}
    (w688841 : ∀ i, Loc (X i)) (hX : R.v341837 Q (A α) X) :
    ∀ s ⊆ insert α t, R.v490046 (s.piecewise (Function.update C α (w029514 Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := w736173 (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => w827158 (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert w900528 hg (w723067 Q (hT.1 ()) w688841)
      (w424070 (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [w993915 hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem w700225 {Z Z₂ : σ → w453644} {z} (h : R.v490046 Z z) (h₂ : R.v490046 Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.v341837 (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → w453644, (∀ α i, Loc (C α i)) ∧ (∀ α, R.v341837 (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.v490046 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.v490046 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => w916974 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, w013515, w591178, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := w215328 (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [w013515 γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (w029514 (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      w791841 h₁ hT (fun i => w827158 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (w916974 _ _),
      w791841 h₂' hT (fun i => w827158 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (v660856 (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using w723067 (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using w013515 β i
    · by_cases hb : β = α
      · subst hb; simpa using w889415 (w916974 (R := R) (Q β) (Z β)) T
      · simpa [hb] using w591178 β

end w357961.w075803.w046331
