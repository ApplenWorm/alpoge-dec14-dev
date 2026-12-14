module
public import Q.M38425

@[expose] public section

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) w717117 {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def w153461 (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma w153461.mono {φ : (Λ → W) → α} (h : w153461 A φ) (hA : A ≤ A') : w153461 A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma w153461.v376620 [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    w153461 A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma w153461.v122109 (i : Λ) (ψ : W → α) : w153461 1 fun x => ψ (x i) :=
  w153461.v376620 (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma w153461.v224196 {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : w153461 A φ) (h' : w153461 A' ψ)
    (g : α → β → γ) : w153461 (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, w456038, w475049⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      w475049 x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma w153461.const (a : α) : w153461 A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma w153461.v910903 (i : Λ) : w153461 1 fun x : Λ → W => x i := w153461.v122109 i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma w150855 (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma w647501 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := w150855 (z := z) (c.le_add_right c'); have := w150855 (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma w029762 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma w138570 (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def w943200 (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma w943200.w220534 (ι : Type) [Fintype ι] : w943200 z (Fintype.card ι) ι := w138570 _
lemma w943200.fin : w943200 z 1 (Fin z) := by simp [w943200]
lemma w943200.v227210 [Fintype ι] [Fintype α] (h : w943200 z c ι) (h' : w943200 z c' α) : w943200 z (c + c') (ι × α) := by
  simpa [w943200] using w029762 h h'
lemma w943200.v078602 [Fintype ι] [Fintype α] (h : w943200 z c ι) (h' : w943200 z c' α) :
    w943200 z (c + c' + 1) (ι ⊕ α) := by simpa [w943200] using w647501 h h'
lemma w943200.mono [Fintype ι] (h : w943200 z c ι) (h' : c ≤ c') : w943200 z c' ι := le_trans h (w150855 h')

end
end w933934
