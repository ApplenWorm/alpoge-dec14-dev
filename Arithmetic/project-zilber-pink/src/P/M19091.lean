import P.M43018
import P.M35780
import P.M97843
import P.M54188
import P.M77652
import P.M82421
import P.M36557

set_option autoImplicit false
noncomputable section
namespace w399838.w764516
open w581521 w693945 Matrix
open w692049 (w793557 w277309 w962158)
def w585373 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : w911996) (D : w063846) (n b : ℕ)

def w161089 : Prop := ∀ n R, w524132 R → n ≤ R → ∃ c ≤ A 9 R, w694372 n c
def w365313 : Prop := ∀ n, w236842 (fun h : w209888.w266558 => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def w548538 : Prop := ∀ D : w063846, w236842 (fun h => w209888.w607465.w394167 h D) (2 * D.n ^ 2)
def w120288 : Prop := ∀ (D : w063846) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.w499190 3, ∀ y, w306800.w943200 D r₀ y → w306800.w943200 D r₀ (v089970 γ y)
def w365036 : Prop := ∃ t : w295602 D.n ℤ, (∀ i, |t i| ≤ b) ∧ w236842 (fun h : w234091.w453409 => h D) t
def w199725 : Prop := ∃ (c : ℝ) (PP : Finset (w473129 D.n)), w265926 (fun h : w581521.w883958 => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  w236842 (fun h : w581521.w112019 ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, w236842 (fun h : w234091.w175482 ∧ 0 < c => h.1 D P P' c h.2) b
def w587219 : Prop := ∀ U y N v, D.w496948 U y → D.v547096 U N v → ∀ i j, |(v i j : ℝ)| ≤ N * w276988.v132842 b y
def w149165 (c : v783488.w122178 D) : Prop := ∃ Φ T, w265926 (fun h : w265926 (fun _ : True => w209888.w417231.w412024 c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def w458504 := w276988.w139441 F fun D _ b => w365036 D b
def w299075 := w276988.w139441 F fun D _ => w199725 D
def w312246 := w276988.w139441 F fun D _ => w587219 D
def w948872 := w276988.w139441 F fun D R b => ∀ c : v783488.w122178 D, w276988.w151962 D R c → w149165 D b c
def w656155 : Prop := ∀ D R, w224615 D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → w063846) (α : ∀ j, w209888.w271790 D (E j)) (β : ∀ j, w209888.w271790 (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ w424436.v782114 (F R) (E j) ∧ w599178 (F R) (α j) ∧ w599178 (F R) (β j) ∧ ∃ U₀, w424436.w488272 (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, w581521.E.w767836 D U y → Minimal (fun V => D.v970510 V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def w566877 := w276988.w139441 F fun D _ b => ∃ y k, (S.C D).w231743 k y ∧ (S.C D).v489348 k y b ∧ Module.finrank ℚ k ≤ b
def w458101 := w276988.w139441 F fun D _ b => ∃ c ≤ b, w236842 (fun h : w209888.w044606 S => h D) c
def w471342 {r : ℕ} (z : w295602 D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.v200799 D 3 w z Δ → W.w381933 D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.v033979 D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def w838138 : Prop := ∃ c ≤ b, ∃ r z, w585373 (fun h : w926680.w926431 S ∧ w926680.v782114 D => h.1 D h.2 n) c r z ∧ w471342 S D b (z D 3)
def w888327 : Prop := ∃ c ≤ b, ∃ r z, w585373 (fun h : w632733.w926431 S ∧ w926680.v782114 D => h.1 D h.2 n) c r z ∧ w471342 S D b (z D 3)

variable {D}
def w830823 (c p E : ℕ) (t : w295602 D.n ℤ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : w427199 D.n ℚ), w692049.v080436 p N → c.factorial ∣ N → D.Hom D g → g *ᵥ w684624 t = w684624 t → w962158 N g → (∃ A, w277309 (γ (N ^ 2)) * g = g * w277309 A) →
    Set.encard {Λ : Set (w427199 D.n ℚ) | ∃ (s : w427199 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ w962158 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * w277309 (w (N ^ 2))⁻¹.1 * g * w277309 A}} ≤ E
def w634059 (p : ℕ) (U : w508236 D.n) (t : w295602 D.n ℤ) (y x : w295602 D.n ℝ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n) : Prop :=
  x ∈ D.v460018 U y ∧ 𝔱 ≤ U ∧ (∀ M, w692049.v080436 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : w508236 D.n) (t : w295602 D.n ℤ) (y x : w295602 D.n ℝ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n) : Prop :=
  w830823 c p E t γ w 𝔱 ∧ w634059 p U t y x w 𝔱
end w399838.w764516
