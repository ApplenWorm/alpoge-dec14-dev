module

public import P.M84161

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

variable {Γ Δ Θ : Type}

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg
theorem w344807 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := measureReal_mono h
theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B :=
  congrArg v780494 (funext fun ω => propext (h ω))
theorem w206529 {A : w131897 → Prop} (h : ∀ ω, ¬A ω) : v780494 A = 0 := by simp [v780494, h]
theorem w268309 {A B C : w131897 → Prop} {b c : ℝ} (hb : v780494 B ≤ b) (hc : v780494 C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : v780494 A ≤ b + c :=
  calc v780494 A ≤ v780494 fun ω => B ω ∨ C ω :=
        w344807 fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ v780494 B + v780494 C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem w278166 {B C : w131897 → Prop} {b c : ℝ} (hb : v780494 B ≤ b) (hc : v780494 C ≤ c) :
    v780494 (fun ω => B ω ∨ C ω) ≤ b + c :=
  w268309 hb hc fun _ hB hC h => h.elim hB hC
theorem w956277 (Z Z' : w131897 → Γ) : v780494 (fun ω => Z ω ≠ Z' ω) = v780494 fun ω => Z' ω ≠ Z ω :=
  w262259 fun _ => ne_comm

macro "w539688" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [v908891, v156606, w136914, w398963, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ e => e
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem w161581 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Z'' : w131897 → Θ} (h : w704569 Z Z')
    (h' : w704569 Z' Z'') : w704569 Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem w810160 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Z'' : w131897 → Θ} (h : w704569 Z Z'')
    (h' : w704569 Z' Z'') : w704569 (v908891 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem w493493 [Nonempty Γ] {f : w131897 → Γ} {Z : w131897 → Δ} (h : w704569 f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem w894535 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) : w704569 X (w136914 X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem w838602 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z) :
    Indep Y Z' := h.mono hY (w656511 Z')
theorem w667195 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z') :
    Indep Z Y := (w838602 h.symm hY).symm
theorem w257808 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} (h : Indep Z₁ (v908891 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (v908891 Z₁ Z₂) := (h.v084743 h').1.symm
theorem w291054 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 E) (h' : w369767 E')
    (hi : Indep E E') : w369767 (v908891 E E') := w250976.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E)
    (h : Indep E Z) (hf : w704569 f Z) :
    w369767 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := w493493 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.w381272 hE fun z => Equiv.addRight (κ z)
theorem w337273 [Fintype Γ] [AddCommGroup Γ] {E f : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E)
    (h : Indep E Z) (hf : w704569 f Z) :
    w369767 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem w447101 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {V : w131897 → ℤ} {Z : w131897 → Δ} (hX : w369767 X)
    (h : Indep X Z) (hV : w704569 V Z) : w369767 (v156606 X V) ∧ Indep (v156606 X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem w664926 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') :
    w294322 E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem w612389 {A : w131897 → Γ} {B : w131897 → Δ} {E : w131897 → Θ} (h : Indep B A)
    (hE : w704569 E A) : w917932 A (v908891 B E) E := by
  have w076789 : Loc E := h.2.1.w966344 hE
  refine ⟨h.2.1, h.1.v908891 w076789, w076789, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : v780494 (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        v780494 (fun ω => B ω = b) * v780494 fun ω => A ω = c ∧ E ω = e :=
      w063112.w880111 (h.mono (w656511 B) (w810160 (w656511 A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (w656511 B) hE).2.2 b e
    have l : v780494 (fun ω => A ω = c ∧ v908891 B E ω = (b, e) ∧ E ω = e) =
        v780494 fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      w262259 fun ω => by simp only [v908891, Prod.mk.injEq]; tauto
    have r : v780494 (fun ω => v908891 B E ω = (b, e) ∧ E ω = e) = v780494 fun ω => B ω = b ∧ E ω = e :=
      w262259 fun ω => by simp only [v908891, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : v780494 (fun ω => A ω = c ∧ v908891 B E ω = (b, e') ∧ E ω = e) = 0 :=
      w206529 fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : v780494 (fun ω => v908891 B E ω = (b, e') ∧ E ω = e) = 0 :=
      w206529 fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem w477446 [Fintype Γ] {A : w131897 → Δ} {B : w131897 → Θ} {V E₀ : w131897 → Γ} (h : Indep A B)
    (hV : w704569 V A) (h₀ : w369767 E₀) : ∃ E : w131897 → Γ, w369767 E ∧ Indep (v908891 E A) B ∧
      v780494 (fun ω => E ω ≠ V ω) ≤ v780494 fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.v908891 h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : w131897 => () :=
    w188743 hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := w445814 (h.1.w966344 hV) h₀ hc I
  have hAB : Indep (w886509 U) (v908891 A B) :=
    w188743 (w063112.w866709 U) hI hU.symm
  refine ⟨E, hE, (hAB.v084743 h).1.mono (fun ω ω' e => ?_) (w656511 B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem w009770 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) :
    ((w136914 X ω : ℤ) : ZMod q) = X ω := by simp [w136914]
theorem w675263 {q : ℕ} (X : w131897 → ZMod q) (ω : w131897) : (0 : ℝ) ≤ (w136914 X ω : ℝ) := by
  unfold w136914; positivity
theorem w413338 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : (w136914 X ω : ℝ) ≤ q := by
  unfold w136914; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem w564940 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : |(w136914 X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (w675263 X ω)).trans_le (w413338 X ω)

end w357961.w080701.w181844
