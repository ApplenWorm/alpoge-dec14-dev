module

public import P.M52671
public import P.M38633
public import P.M58451
public import P.M71008
import P.M19465

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def w342987.Pair (S : w342987 dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (v834982 dep T).Nonempty ∧ Z = S.w824822 z T θ ∧ b = S.w421557 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : w846893.v973332 dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.w257974 ω γ ∧ b = S.w694382 ω γ
private theorem w217851 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : w689164 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [w689164.eval, *]

namespace w342987
variable (S : w342987 dep) (t : w846893.v973332 dep → ℕ)
  (b b' : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))
private theorem w249343 : S.v804134 t (b ⊔ b') = S.v804134 t b ⊔ S.v804134 t b' := by
  simp only [v804134, Submodule.map_sup, w338369]
private theorem w439490 : S.v804134 t (b ⊓ b') = S.v804134 t b ⊓ S.v804134 t b' := by
  simp only [v804134, Submodule.map_inf _ S.h.bas.equivFun.injective, w033400]
private theorem v598649 : 0 < Fintype.card (w529675 S.p dep S.P.N) := by
  have := S.ok.w641148
  rw [S.ok.w339360] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [w846893.w935783, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem w045914 : 0 ≤ w850890 b b' ∧ w850890 b b' ≤ Fintype.card (w529675 S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (w646443 S.p) b' : ℝ) ≤ Module.finrank (w646443 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (w646443 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (w529675 S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold w850890; linarith [(Module.finrank (w646443 S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem w504956 {e : ℝ}
    (total : |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤ e) :
    |w850890 b b' * w553964 (S.v382616 t) -
      S.X.w702372 S.P * (w850890 b b' /
        Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := w045914 S b b'
  have hn : (0 : ℝ) < Fintype.card (w529675 S.p dep S.P.N) := by exact_mod_cast v598649 S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : w850890 b b' * w553964 (S.v382616 t) - S.X.w702372 S.P * (w850890 b b' / Fintype.card (w529675 S.p dep S.P.N)) =
      w850890 b b' / Fintype.card (w529675 S.p dep S.P.N) *
        (Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end w342987

theorem w342987.w176825 (S : w342987 dep) (t : w846893.v973332 dep → ℕ) {α : Type}
    (b : α → Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) (x y : w689164 α) :
    w919496.rel (x.eval fun a => S.v804134 t (b a)) (y.eval fun a => S.v804134 t (b a)) =
      w850890 (x.eval b) (y.eval b) * w553964 (S.v382616 t) := by
  rw [w217851 (w342987.w249343 S t) (w342987.w439490 S t), w217851 (w342987.w249343 S t) (w342987.w439490 S t),
    w919496.w759258, ← w342987.w249343]
  show w553964 _ - w553964 _ = _
  rw [w602720.w357344 S t, w602720.w357344 S t, w850890, sub_mul]

private theorem w874003.v873474 {Q Q' : w342987 dep → ℝ → Prop} (h : w874003 dep Q) (h' : w874003 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    w874003 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem w342987.w345579 (S : w342987 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.w702372 S.P ≤ C' * S.P.ε * S.X.w702372 S.P := by
  gcongr
  exacts [S.w309776.le, S.ok.ε_pos.le]

private theorem w775705 (dep : ι → ℕ) (C₀ : ℝ) :
    w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.v129527 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      w919496.v560712 (S.w626286 t Z) (S.v804134 t b) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (w071309 dep C₀).v873474 (w780895 dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.w345579 h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.w345579 h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.w298902⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.w298902⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem w527905 (dep : ι → ℕ) :
    w874003 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : w689164 α),
    (x.v783589 fun a => S.Pair (Z a) (b a)) → (y.v783589 fun a => S.Pair (Z a) (b a)) →
    |w919496.rel (x.eval Z) (y.eval Z) - S.X.w702372 S.P * (w850890 (x.eval b) (y.eval b) /
      Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))| ≤
        C * (w756867 x + w756867 y) * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := w211147 dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, w305471⟩ := w775705 dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, w626286⟩ := w843673 dep C₀
  obtain ⟨C₃, ε₃, -, w534038, tot⟩ := v333875 dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ w534038)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.w345579 (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.w345579 ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.w345579 ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (w305471 S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := w110972 (O := S.X.v129527 S.P) (M := S.X.M S.P) (c := w553964 (S.X.v129527 S.P))
    (fun A _ h => S.w940497 t A h) (fun A h₁ h₂ => (w626286 S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [w342987.w176825] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have w293067 := w342987.w504956 S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ w756867 x + w756867 y := by exact_mod_cast (w548518 x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (w919496.rel (x.eval Z) (y.eval Z)) (w850890 (x.eval b) (y.eval b) * w553964 (S.v382616 t))
    (S.X.w702372 S.P * (w850890 (x.eval b) (y.eval b) /
      Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end w357961.w560388.w779380
