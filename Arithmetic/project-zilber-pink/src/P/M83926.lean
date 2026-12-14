import P.M26497
import P.M19091
import P.M22481
import P.M35247
import P.M25189

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521 w581521.w063846 Matrix w693945
open w764516 (w199725 w365036 w299075 w458504)
open w581521.Top (w925012)
open w581521.W (v699051)
open Module (finrank)
section
variable (S : w911996) (D D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : w295602 D'.n ℝ)
def w614822 (P P' : w473129 D.n) (c : ℝ) := w236842 fun h : w234091.w561525 ∧ 0 < c => h.1 D P P' c h.2
def w621393 := w236842 fun h : w234091.w811975 => h D
def w094900 := w236842 fun h : Top.w906669 ∧ w925012 D D' α z => h.1 D D' α z h.2
def w796996 := w236842 fun h : E.w678753 S ∧ D.Hom D' α => h.1 D D' α h.2
def w483016 (O : Set (w295602 D.n ℝ)) := w236842 fun h : Top.w462683 S D O => h
variable {D D'}
def w504118 (C : D.v410370) (C' : D'.v410370) := w236842 fun h : Top.w705812 ∧ w925012 D D' α z => h.1 D D' C C' α z h.2
end

def w349564 : Prop := ∀ D R, w524132 R → w693945.w117227 D R → ∃ c ≤ A 30 R, w789735 D c
def w167898 : Prop := ∀ (D : w063846) R z, w524132 R → D.n ≤ R → w436018 ℝ R z → D.w107538 (D.v804134 z) = ⊥ → w234091.w591806 (D.v804134 z) (A 9 R)
def w019768 : Prop := ∀ D D' R, w224615 D R → w224615 D' R → w224615 (w406886.w184345 D D') (A 1 R)
def w865193 : Prop := ∀ (D : w063846) b B Γ, w317122 D 3 b → w926680.w816164 D Γ B → ∀ γ ∈ D.w499190 3, ∃ t ∈ D.w499190 3, w421579 ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def w058167 : Prop := ∀ F, w265480 F → w399838.w883958 F → w299075 (w733626 F)
def w691355 : Prop := ∀ F, w265480 F → w276988.w775187 F → w458504 (w733626 F)
def w246066 : Prop := ∀ (D : w063846) (C : D.v410370) R, w524132 R → w693945.w117227 D R → w199725 D R → w365036 D R → w130663 C (A 99 R)
def w052837 : Prop := ∀ (D : w063846) (C : D.v410370) b, w524132 b → D.n ≤ b → w123946 b (C.ζ 3) → w988602 C b → w587303 C b → w130663 C b → w260641 C (A 9 b)
def w091310 : Prop := ∀ D D' α z R, w224615 D R → w224615 D' R → w599178 R α → w436018 ℝ R z → w925012 D D' α z → w199725 (w406886.w184345 D D') R →
  ∃ c ≤ A 99 R, w094900 D D' α z c

def w796165 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, w524132 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → w671894 R G → G (p, q) → {q' | G (p, q')}.Countable → w357067 k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ w357067 k' (A 3 R * (η + 1)) q
def w299024 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370) α z R, w524132 R → C.r 3 ≤ R → C'.r 3 ≤ R → w123946 R (C'.ζ 3) →
  (∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ D'.X) → w671894 R (w547025 D.X (C.θ 3) fun y => C'.θ 3 (w343542 α *ᵥ y + z)) → w504118 α z C C' (A 20 R)
def w796564 : Prop := ∀ (D : w063846) (C : D.v410370) R, w524132 R → C.r 3 ≤ R → w671894 R (w547025 D.X (C.θ 3) (C.θ 3)) → w293061.w784813 C (A 20 R)
variable (F : ℕ → ℕ) (S : w911996)
def w023567 : Prop := ∀ D D' α R, w224615 D R → w224615 D' R → w599178 R α → D.Hom D' α → ∃ c ≤ F R, w796996 S D D' α c
def w473844 : Prop := ∀ D R, w224615 D R → w293061.w784813 (S.C D) (F R)
def w415423 : Prop := ∀ D U₀ R, w424436.w488272 R D U₀ → ∃ c ≤ F R, w483016 S D (w398963 U₀) c
def w091749 : Prop := w299024 → ∀ F S, w265480 F → w451509 F S → w023567 (w733626 F) S
def w372179 : Prop := w796564 → ∀ F S, w265480 F → w451509 F S → w473844 (w733626 F) S
def w860021 : Prop := w019768 → w091310 → w299024 → ∀ F S, w265480 F → w451509 F S → w424436.w009005 F → w299075 F → w415423 F S → v116446 (w733626 F) S
def w270490 : Prop := w246066 → ∀ F S, w265480 F → w299075 F → w458504 F → w927362 (w733626 F) S
theorem w365333 {F S} (n : ∀ D, w102596 (S.C D)) (a : v116446 F S) (b : w527224 F S) (c : w927362 F S) : w837616 F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def w109347 : Prop := ∀ D R, w224615 D R → v699051 D → ∃ c ≤ F R, w236842 (fun h : w926680.w711017 ∧ v699051 D => h.1 D h.2 D.n) c
def w734109 : Prop := ∀ n R, w524132 R → n ≤ R → ∃ c ≤ F R, w236842 (fun h : w926680.w117873 => h n) c
def w092046 : Prop := ∀ F, w265480 F → w399838.w883958 F → w424436.w744042 F → w561525.w221024 (w733626 F)
def w215467 : Prop := w865193 → ∀ F, w265480 F → w399838.w883958 F → w561525.w221024 F → w109347 F → w734109 F → w561525.w986109 (w733626 F)
end w399838.w651187
