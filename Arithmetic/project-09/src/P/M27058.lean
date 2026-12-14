module

public import P.M73749

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace w357961.w080701

abbrev w131897 := v257026 v642603
abbrev w328301 := w354531 v642603
def w682678 : Measure w131897 :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (w855532.size m))).toMeasure
instance : IsProbabilityMeasure w682678 := by unfold w682678; infer_instance
def v780494 (A : w131897 → Prop) : ℝ := w682678.real {ω | A ω}
open Classical in
def w631387 (I : Finset v642603) (A : w131897 → Prop) : ℝ :=
  w932335.v780494 fun x : (n : I) → Fin (w855532.size (n : v642603)) => A (v973109 I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : w131897 → Γ) : Prop := ∃ I : Finset v642603, DependsOn Z (I : Set v642603)
abbrev v908891 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w131897 → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev w205776 (g : w328301) (Z : w131897 → Γ) : w131897 → Γ := Z ∘ g.1.symm
def w886509 (I : Finset v642603) : w131897 → ((n : I) → Fin (w855532.size (n : v642603))) := fun ω n => ω n
def w369767 [Fintype Γ] (E : w131897 → Γ) : Prop := Loc E ∧ ∀ c, v780494 (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : w131897 → Γ) (Z' : w131897 → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, v780494 (fun ω => Z ω = c ∧ Z' ω = z) = v780494 (fun ω => Z ω = c) * v780494 (fun ω => Z' ω = z)
def w380137 {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, w131897 → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, v780494 (fun ω => ∀ α, Z α ω = c α) = ∏ α, v780494 (fun ω => Z α ω = c α)
def w917932 (Z : w131897 → Γ) (Z' : w131897 → Δ) (E : w131897 → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, v780494 (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * v780494 (fun ω => E ω = e) =
    v780494 (fun ω => Z ω = c ∧ E ω = e) * v780494 (fun ω => Z' ω = z ∧ E ω = e)
def w294322 (Z Z' : w131897 → Γ) : Prop := ∀ c, v780494 (fun ω => Z ω = c) = v780494 (fun ω => Z' ω = c)
def w704569 (Z' : w131897 → Δ) (Z : w131897 → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : w131897 → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (v780494 fun ω => Z ω = c)
def v527728 [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def w066047 (τ : ℕ → Equiv.Perm ℕ) (n : v642603) : v642603 := (n.1, τ n.1 n.2)
def w266480 (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm w131897 where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def w617952 (g : w328301) (I I' : Finset v642603) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = w266480 τ ∧ (∀ n, w066047 τ (w066047 τ n) = n) ∧ I.image (w066047 τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → w066047 τ n = n

structure w036615 where
  g : w328301
  I : Finset v642603
namespace w036615
def v910903 (B : w036615) : v973332 v642603 := v973332.move B.g.1 (w253013 B.I)
def w511153 (B : w036615) : v973332 v642603 := v973332.move B.g.1 (v187697 B.I)
def Is {Γ : Type} (B : w036615) (Z : w131897 → Γ) : Prop := Setoid.ker Z = B.v910903
def w901580 {Γ : Type} (B : w036615) (Z : w131897 → Γ) : Prop := B.v910903 ≤ Setoid.ker Z
def w490609 {Γ : Type} (B : w036615) (Z : w131897 → Γ) : Prop := Loc Z ∧ B.w511153 ≤ Setoid.ker Z
def move (g : w328301) (B : w036615) : w036615 := ⟨g * B.g, B.I⟩
def v114596 (I : Finset v642603) : w036615 := ⟨1, I⟩
def v265048 (B B₁ B₂ : w036615) : Prop :=
  ∃ (g : w328301) (I₁ I₂ : Finset v642603), Disjoint I₁ I₂ ∧ B₁.v910903 = (w036615.mk g I₁).v910903 ∧ B₁.w511153 = (w036615.mk g I₁).w511153 ∧
    B₂.v910903 = (w036615.mk g I₂).v910903 ∧ B₂.w511153 = (w036615.mk g I₂).w511153 ∧
    B.v910903 = (w036615.mk g (I₁ ∪ I₂)).v910903 ∧ B.w511153 = (w036615.mk g (I₁ ∪ I₂)).w511153
end w036615

def v558972 (q l : ℕ) : v642603 := (q - 2, l)
def v724479 (q l : ℕ) : w131897 → ZMod q := fun ω => ((ω (v558972 q l) : ℕ) : ZMod q)

end w357961.w080701
