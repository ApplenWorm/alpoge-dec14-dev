import P.M87425

noncomputable section

namespace w439130.w618655

structure w639696 where
  val : ℝ

abbrev v874003 (x : ℝ) : w639696 := ⟨x⟩

instance : v074912 w639696 := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace w733139
variable {α : Type} [v074912 α]

theorem w018938 {f : α → ℝ} (h : w733139 f) (h' : w733139 fun a => (f a)⁻¹) : w733139 fun a => v874003 (f a) := h.v908891 h'

@[fun_prop] theorem w443212 {f : α → w639696} (h : w733139 f) : w733139 fun a => (f a).val :=
  h.w614719 fun _ => Nat.le_add_right _ _

theorem w248604 {f : α → w639696} (h : w733139 f) : w733139 fun a => (f a).val⁻¹ := h.w614719 fun _ => Nat.le_add_left _ _

theorem w293518 {f : α → ℝ} {g : α → w639696} (hf : w733139 f) (hg : w733139 g) : w733139 fun a => f a / (g a).val :=
  hf.w284828 hg.w248604

theorem w855589 (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : w733139 fun a => (f a)⁻¹ := (const (1 : ℝ)).w610863 fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem w089580 (f : α → ℕ) : w733139 fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).w610863 fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem w874928 {f : α → w639696} {g : α → ℝ} (hf : w733139 f) (hg : w733139 g) (h : ∀ a, 1 ≤ g a) :
    w733139 fun a => v874003 ((f a).val / g a) :=
  w018938 (hf.w443212.w284828 (w855589 g h)) (by simpa using hg.w293518 hf)

theorem choose {β : Type} [v074912 β] {Q : α → β → Prop} {B : α → ℕ} (hB : w733139 B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, w733139 c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.w614719 h1, h2⟩

end w733139

end w439130.w618655
