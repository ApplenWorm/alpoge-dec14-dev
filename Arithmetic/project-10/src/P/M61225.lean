module

public import P.M52671
public import P.M38633
public import P.M58451
public import P.M71008

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def w342987.Pair (S : w342987 dep) (Z : S.Ω.Sub Unit) (b : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (v834982 dep T).Nonempty ∧ Z = S.w824822 z T θ ∧ b = S.w421557 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : w846893.v973332 dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.w257974 ω γ ∧ b = S.w694382 ω γ
private theorem w217851 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : w689164 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [w689164.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [w689164.eval, ih, ih', inf]

namespace w342987
variable (S : w342987 dep) (t : w846893.v973332 dep → ℕ) (b b' : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))
private theorem w249343 : S.v804134 t (b ⊔ b') = S.v804134 t b ⊔ S.v804134 t b' := by
  rw [v804134, Submodule.map_sup, w338369, v804134, v804134]
private theorem w439490 : S.v804134 t (b ⊓ b') = S.v804134 t b ⊓ S.v804134 t b' := by
  rw [v804134, Submodule.map_inf _ S.h.bas.equivFun.injective, w033400, v804134, v804134]
private theorem w357344 : w553964 (S.v804134 t b) = Module.finrank (w646443 S.p) b * w553964 (S.v382616 t) := by
  rw [v804134, w425310, LinearEquiv.finrank_map_eq]
private theorem w155689 :
    Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N) = Fintype.card (w529675 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem v598649 : 0 < Fintype.card (w529675 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [w846893.w935783] using S.w161285⟩⟩
private theorem w045914 : 0 ≤ w850890 b b' ∧ w850890 b b' ≤ Fintype.card (w529675 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (w646443 S.p) b' : ℝ) ≤ Module.finrank (w646443 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (w646443 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (w529675 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.w155689)
  rw [w850890]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (w646443 S.p) b')]
private theorem w504956 {e : ℝ} (total : |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤ e) :
    |w850890 b b' * w553964 (S.v382616 t) -
      S.X.w702372 S.P * (w850890 b b' / Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (w529675 S.p dep S.P.N) := Nat.cast_pos.2 S.v598649
  obtain ⟨low, high⟩ := S.w045914 b b'
  have factor : w850890 b b' * w553964 (S.v382616 t) - S.X.w702372 S.P * (w850890 b b' / Fintype.card (w529675 S.p dep S.P.N)) =
      w850890 b b' / Fintype.card (w529675 S.p dep S.P.N) *
        (Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P) := by
    field_simp
  rw [S.w155689, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end w342987

theorem w342987.w176825 (S : w342987 dep) (t : w846893.v973332 dep → ℕ) {α : Type}
    (b : α → Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) (x y : w689164 α) :
    w919496.rel (x.eval fun a => S.v804134 t (b a)) (y.eval fun a => S.v804134 t (b a)) =
      w850890 (x.eval b) (y.eval b) * w553964 (S.v382616 t) := by
  rw [w217851 (S.w249343 t) (S.w439490 t), w217851 (S.w249343 t) (S.w439490 t), w919496.w759258, ← S.w249343,
    w230914, w230914, S.w357344, S.w357344, w850890, sub_mul]

private theorem w874003.v873474 {Q Q' : w342987 dep → ℝ → Prop} (h : w874003 dep Q) (h' : w874003 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    w874003 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', w748670, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ w748670, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem w342987.w345579 (S : w342987 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.w702372 S.P ≤ C' * S.P.ε * S.X.w702372 S.P := by
  gcongr
  exacts [S.w309776.le, S.ok.ε_pos.le]

private theorem w775705 (dep : ι → ℕ) (C₀ : ℝ) : w874003 dep fun S C => ∀ t, S.v893965 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.v129527 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ w919496.v560712 (S.w626286 t Z) (S.v804134 t b) ≤ C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (w071309 dep C₀).v873474 (w780895 dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.w345579 le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.w345579 le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.w064603 z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.w761950 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem w527905 (dep : ι → ℕ) : w874003 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : w689164 α),
    (x.v783589 fun a => S.Pair (Z a) (b a)) → (y.v783589 fun a => S.Pair (Z a) (b a)) →
    |w919496.rel (x.eval Z) (y.eval Z) - S.X.w702372 S.P * (w850890 (x.eval b) (y.eval b) /
      Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))| ≤ C * (w756867 x + w756867 y) * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := w211147 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((w775705 dep C₀).v873474 (w843673 dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.w345579 le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.w345579 le)).v873474 (v333875 dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.w345579 le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.w345579 le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.w345579 le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨w223371, w741925⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have w395860 := w110972 (f := S.w626286 t) (b := fun a => S.v804134 t (b a)) (fun Z _ => S.w940497 t Z) (w741925 t ht)
    (hx.mono fun a => w223371 t ht _ _) (hy.mono fun a => w223371 t ht _ _)
  have w877941 := S.w504956 t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.w702372 S.P := (abs_nonneg _).trans w877941
  have size : (1 : ℝ) ≤ w756867 x + w756867 y := by exact_mod_cast (w548518 x).trans (Nat.le_add_right ..)
  rw [S.w176825] at w395860
  calc _ ≤ _ := abs_sub_le _ (w850890 (x.eval b) (y.eval b) * w553964 (S.v382616 t)) _
    _ ≤ 5 * (w756867 x + w756867 y) * (C * S.P.ε * S.X.w702372 S.P) + (w756867 x + w756867 y) * (C * S.P.ε * S.X.w702372 S.P) :=
      add_le_add w395860 (w877941.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end w357961.w560388.w779380
