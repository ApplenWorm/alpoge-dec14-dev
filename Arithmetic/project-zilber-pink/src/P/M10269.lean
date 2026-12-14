module

public import P.M84136
import P.M77114
import P.M67367
import P.M69368
import P.M28002

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

namespace w141786
variable {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem v182645 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m :=
  w229177.v182645 r b a m e f
theorem w428314 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.v122109 (b k) (a i) :=
  w229177.w428314 r b a m
theorem w326539 {S : Type} (𝒰 : Ultrafilter S) (r : S → w141786 C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).v122109 b a ≤ B) :
    ∃ r' : w141786 C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) :=
  w229177.w326539 𝒰 r h
end w141786

theorem w141786.w633124.v388146 {C R : Type} {r : w879198 C R} (h : r.w633124) : r.v388146.w633124 := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.v480196 ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.v480196 ∘ f) :=
    funext fun i => Tag.ext rfl (show -((f i).h + c) = -(f i).h + -c by ring)
  constructor <;> intros <;> simp only [w141786.w703749, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : w961244.{0} ℚ) {ι : Type} [Fintype ι]

structure v501792 (A B : M.tov747052.Sub Unit) where
  N : w322504.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.tov747052.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  w662584 : ∀ (ι : Type) [Fintype ι] (S T : M.tov747052.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  w598100 : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  w781684 : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  w922302 : ∀ (ι : Type) [Fintype ι] (S T : M.tov747052.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  w639203 : ∀ (ι : Type) [Fintype ι] (S T : M.tov747052.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  w517221 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.tov747052.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  w652082 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.tov747052.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.v663963 t) = (read κ T).v663963 t

open w229177 in
theorem w180387 (A B : M.tov747052.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (v501792 M A B) :=
  ⟨{ N := M.v728589 A B h hfin, read := v377247 h hfin
     surj := fun _ _ S => ⟨v834982 S, w543169 S, w462574 S, w912677 S⟩
     w662584 := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [w349089, w234920 h₁ h₂, w234920 h₃ h₄]
     w598100 := fun _ _ => w093183 w433408
     w781684 := fun _ _ => w093183 w535105
     w922302 := fun _ _ S T h₁ h₂ h₃ h₄ => w093183 <| by
       rw [w819697, w234920 h₁ h₂, w234920 h₃ h₄]
     w639203 := fun _ _ S T h₁ h₂ h₃ h₄ => w093183 <| by
       rw [w754683, w234920 h₁ h₂, w234920 h₃ h₄]
     w517221 := fun t S h₁ h₂ => w093183 <| by rw [w277115, w234920 h₁ h₂]
     w652082 := fun t T h₁ h₂ => w093183 <| by rw [w278433, w234920 h₁ h₂, inf_comm] }⟩
end len

namespace w256928
variable {C R : Type} [Preorder C] [Preorder R] {r r' : w141786 C R} (ρ : w256928 r)
  {ι κ μ ν w568087 : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype w568087]

theorem w022303 (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.v832052 b a) := by
  rw [w229177.w022303, w141786.v832052, ENNReal.ofReal_coe_nnreal]
theorem w955926 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.v122109 b a) := by
  rw [w229177.w955926, w141786.v122109, ENNReal.ofReal_coe_nnreal]
theorem w003027.v557380 {ρ : w256928 r} {ρ' : w256928 r'} {b₀ : w568087 → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : w003027 ρ ρ' b₀ ι A A') (hB : w003027 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  w229177.w336662 hN hA hB
end w256928

namespace w256928
variable {C R : Type} {r r' : w879198 C R} (ρ : w256928 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w115402 {u u₀ : C} (h : r.w170130 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b :=
  w229177.w115402 ρ h c b
theorem w133585 {τ t₀ : R} (h : r.w173425 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ :=
  w229177.w133585 ρ h c a
theorem w048140 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.v036057 k₀ γ c b) :=
  w229177.w048140 ρ k₀ γ c b
theorem w725949 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) ≤ ε :=
  w229177.w725949 ρ k₀ γ c b hε
theorem w281881 (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.v036057 k₀ γ c b ≤ ρ.v036057 k₀ γ c' b' :=
  w229177.w281881 ρ k₀ γ hc hb
theorem w774388 (h : r.w633124) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.v036057 k₀ γ c b'} (ρ.v036057 k₀ γ c b) :=
  w229177.w774388 ρ k₀ γ c b h
theorem w741517 (ρ' : w256928 r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    w003027 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.v036057 k₀ γ c b) (ρ'.v036057 k₀ γ c b) :=
  w229177.w741517 ρ k₀ γ c b ρ'
end w256928
end w357961.v174784
