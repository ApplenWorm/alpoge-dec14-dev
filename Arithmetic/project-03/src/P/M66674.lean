module
public import P.M80009
public import P.M90543
public import P.M81798
public import P.M13027
public import P.M75338
public import P.M54035
public import P.M73841
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open NumberField Module

def w366477 (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ w070969 g M (b g M) ∧ w837310 g M hM (δ g M) ∧
      w089519 g M hM

theorem w572302 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : w316655 M₁ C₁) (h₂ : w554724 L C₂) :
    w087014 (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ w799057 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ w799057 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem w423656 {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : w408296 L₁ N) (hT : w366477 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w073470 g M hM) :
    w413407 (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, w877461⟩ := h₁ M hM d₁
  obtain ⟨hb, w285542, w498103, w143018⟩ := h₂ M hM d₂
  exact ⟨hN, hb, w877461, w285542, hC g M hM d₃, w498103, w143018⟩


theorem w513515 {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : w413407 L N δ b) :
    w554724 (fun g => L g * L g) (w573305 N δ b) :=
  w068211 L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    w559743 g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem w394718 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : w316655 M₁ C₁) (hIn : w413407 L N δ b) :
    w087014 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈w573305 N δ b g M d⌉₊) :=
  w572302 hθ (w513515 hIn)

theorem w229783 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : w316655 M₁ C₁)
    (hIn : w413407 L N δ b) (hD : w217057 D) (hb : w548258)
    (hgen : w799726) (w167755 : w605719) :
    w348852 (w283176 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈w573305 N δ b g M d⌉₊) D w945773) := by
  have h₅ : w161109 := w221130
  have w030833 := w385360 w047247
    (w678005 w047247 w857937)
    (w492953 w252568
      w663789)
  have w573381 := w908639 w167755 w446031
    (w734659 w167755)
    (w282992 (w031483 w030833))
  exact w160412 _ _ _ _ (w394718 hθ hIn) hD
    (w605226 w570532 w101735
      w966955 w573381 hb hgen h₅)
    (w042276 w839077 w734905
      w765408
      (w501387 w338888 w566863))
    w602273 h₅
    (w011599 w570532 w511757 w573381
      hb h₅)

theorem w001592 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : w316655 M₁ C₁)
    (hP : w408296 L₁ N) (hT : w366477 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w073470 g M hM)
    (hD : w217057 D) (hb : w548258) (hgen : w799726)
    (w167755 : w605719) :
    w348852 (w283176
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈w573305 N δ b g M d⌉₊) D w945773) :=
  w229783 hθ (w423656 hP hT hR hC) hD hb hgen w167755

theorem w827192 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : w316655 M₁ C₁) (hA : w775996 D) :
    w148687 (fun g n => 8 * M₁ (8 * g) n) D
      (w849954 C₁ D fun D _ => w281536 D) :=
  w892827 w610916 w347958 hθ hA

def w763440 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  w348852 C ∧ w647700 ∧ w568448

theorem w695794 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : w316655 M₁ C₁) (hP : w408296 L₁ N) (hT : w366477 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w073470 g M hM)
    (hD : w217057 D) (hb : w548258) (hgen : w799726)
    (w167755 : w605719) (w326255 : w647700) (w589802 : w568448) :
    w763440 (w283176
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈w573305 N δ b g M d⌉₊) D w945773) :=
  ⟨w001592 hθ hP hT hR hC hD hb hgen w167755, w326255, w589802⟩

end w439130.w611278.w960567
