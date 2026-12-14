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
theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B := congrArg v780494 (funext fun ω => propext (h ω))
theorem w206529 {A : w131897 → Prop} (h : ∀ ω, ¬A ω) : v780494 A = 0 := by
  rw [v780494, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem w268309 {A B C : w131897 → Prop} {b c : ℝ} (hb : v780494 B ≤ b) (hc : v780494 C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    v780494 A ≤ b + c :=
  calc v780494 A ≤ v780494 fun ω => B ω ∨ C ω := w344807 fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ v780494 B + v780494 C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem w278166 {B C : w131897 → Prop} {b c : ℝ} (hb : v780494 B ≤ b) (hc : v780494 C ≤ c) : v780494 (fun ω => B ω ∨ C ω) ≤ b + c :=
  w268309 hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem w956277 (Z Z' : w131897 → Γ) : v780494 (fun ω => Z ω ≠ Z' ω) = v780494 fun ω => Z' ω ≠ Z ω := w262259 fun _ => ne_comm

macro "w539688" : tactic =>
  `(tactic| (intro ω ω' h; simp only [v908891, v156606, w136914, w398963, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ h => h
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ h => congrArg Prod.fst h
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := fun _ _ h => congrArg Prod.snd h
theorem w161581 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Z'' : w131897 → Θ} (h : w704569 Z Z') (h' : w704569 Z' Z'') : w704569 Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem w810160 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Z'' : w131897 → Θ} (h : w704569 Z Z'') (h' : w704569 Z' Z'') :
    w704569 (v908891 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem w493493 [Nonempty Γ] {f : w131897 → Γ} {Z : w131897 → Δ} (h : w704569 f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem w894535 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) : w704569 X (w136914 X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem w838602 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z) : Indep Y Z' :=
  h.mono hY (w656511 _)
theorem w667195 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z') : Indep Z Y :=
  h.mono (w656511 _) hY
theorem w257808 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} (h : Indep Z₁ (v908891 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (v908891 Z₁ Z₂) := (h.v084743 h').1.symm
theorem w291054 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 E) (h' : w369767 E') (hi : Indep E E') :
    w369767 (v908891 E E') := w250976.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (hf : w704569 f Z) : w369767 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := w493493 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.w381272 hE fun z => Equiv.addRight (κ z)
theorem w337273 [Fintype Γ] [AddCommGroup Γ] {E f : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (hf : w704569 f Z) : w369767 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem w447101 {q : ℕ} [NeZero q] {X : w131897 → ZMod q} {V : w131897 → ℤ} {Z : w131897 → Δ} (hX : w369767 X) (h : Indep X Z)
    (hV : w704569 V Z) : w369767 (v156606 X V) ∧ Indep (v156606 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem w664926 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : w294322 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem w612389 {A : w131897 → Γ} {B : w131897 → Δ} {E : w131897 → Θ} (h : Indep B A) (hE : w704569 E A) :
    w917932 A (v908891 B E) E := by
  have lE := h.2.1.w966344 hE
  refine ⟨h.2.1, h.1.v908891 lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | w713276
  · have h₁ := (w667195 h (w810160 (w656511 A) hE)).2.2 b (c, e')
    have h₂ := (w667195 h hE).2.2 b e'
    simp only [v908891, Prod.mk.injEq] at h₁ ⊢
    rw [w262259 (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      w262259 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [v908891, Prod.mk.injEq]
    rw [w206529 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => w713276 (h.2.1.2.symm.trans h.2.2),
      w206529 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => w713276 (h.1.2.symm.trans h.2)]
    ring

theorem w477446 [Fintype Γ] {A : w131897 → Δ} {B : w131897 → Θ} {V E₀ : w131897 → Γ} (h : Indep A B) (hV : w704569 V A)
    (h₀ : w369767 E₀) : ∃ E : w131897 → Γ, w369767 E ∧ Indep (v908891 E A) B ∧
      v780494 (fun ω => E ω ≠ V ω) ≤ v780494 fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.v908891 h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [v780494]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := w445814 (h.1.w966344 hV) h₀ triv I
  have hT : Indep (w886509 U) (v908891 A B) :=
    w188743 (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, w838602 (hT.v084743 h).1 (w810160 (w161581 hf ?_) (w240671 _ _)), hpr⟩
  exact w810160 (w810160 (fun _ _ _ => rfl) (w161581 hV (w240671 _ _))) (w918754 _ _)

theorem w009770 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : ((w136914 X ω : ℤ) : ZMod q) = X ω := by simp [w136914]
theorem w675263 {q : ℕ} (X : w131897 → ZMod q) (ω : w131897) : (0 : ℝ) ≤ (w136914 X ω : ℝ) := by simp [w136914]
theorem w413338 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : (w136914 X ω : ℝ) ≤ q := by
  rw [w136914, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem w564940 {q : ℕ} [NeZero q] (X : w131897 → ZMod q) (ω : w131897) : |(w136914 X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (w675263 X ω)]
  exact w413338 X ω

end w357961.w080701.w181844
