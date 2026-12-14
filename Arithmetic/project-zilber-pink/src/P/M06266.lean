import P.M06210
import P.M19091
import P.M31386
import P.M78877
import P.M56581
import P.M23102
import P.M01950
import P.M45628

set_option autoImplicit false
noncomputable section
namespace w399838.X
open w581521 w693945 Matrix NumberField
open w692049 (w793557 w962158)
open w306800 (w528174 w943200 w767388 w799124)
variable (F : ℕ → ℕ) (S : w911996)
def w741866 (P : ℕ → ℕ → Prop) : Prop := ∀ n R, w524132 R → n ≤ R → ∃ c ≤ F R, P n c
def w159674 (P : w063846 → ℕ → Prop) : Prop := ∀ D R, w224615 D R → ∃ c ≤ F R, P D c
def w497402 (P : w063846 → ℕ → Prop) : Prop := ∀ D R, w424436.v782114 R D → ∃ c ≤ F R, P D c

def w064892 : Prop := ∀ R, w524132 R → w693945.v523025 R
def w786125 := w741866 F fun n => w236842 fun h : w926680.w786125 => h n
def w181703 := w741866 F fun n => w236842 fun h : w926680.w181703 => h n
def w484133 := w741866 F fun n => w236842 fun h : w926680.w484133 => h n
def w220970 := w159674 F fun D => w236842 fun h : w209888.w220970 => h D

def w876214 : Prop := ∀ (D : w063846) R k, w224615 D R → (∀ i, D.w387038 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, w123946 (F R) ζ ∧ w236842 (fun h : H.w876214 ∧ ∀ i, D.w387038 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def w956112 : Prop := ∀ D n R, w424436.v782114 R D → n ≤ R → w764516.w838138 S D n (F R)
def w112615 : Prop := ∀ D n R, w424436.v782114 R D → n ≤ R → w764516.w888327 S D n (F R)
def v824674 : Prop := M.v824674 F S fun b 𝒢 => ∀ g ∈ 𝒢, C.w294455 b g
def w248785 : Prop := ∀ D R, w224615 D R → Top.w976102 D → ∃ c ≤ F R, ∃ n ≤ F R, w020244 S D c n

def w137743 {D : w063846} (p E : ℕ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (δ : w427199 D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, w962158 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', w692049.w137743 p E' γ w δ
section
variable (D : w063846) (r₀ : ℕ) [Fact r₀.Prime]
def w134802 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : w793557 p) y γ, w293723.w686899 v → w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → w767388 (S.C D) v y → (S.C D).w180751 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w692049.w269440 c p ∧ w137743 p (p ^ c') γ w δ
def w185776 (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), w943200 D r₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η →
  w380013.v893965 D U t y → D.v699124 U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, w293723.w686899 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w217210 r₀ (γ r₀) 1 → w799124 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w692049.w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ w764516.Sub c' p E U t y x γ w 𝔱
end
def w021439 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], w224615 D R → Top.w976102 D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, w123946 (F R) ζ ∧ w134802 S D r₀ c c' ζ
def w870567 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], w224615 D R → Top.w976102 D → Lie.v114827 D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, w185776 S D r₀ c c'
structure w231743 (D : w063846) (U₀ : w508236 D.n) (R : ℕ) : Prop where
  w996693 : Top.w488272 D U₀
  sz : w693945.w117227 D R
  w457948 : (S.C D).r 3 ≤ R ∧ w123946 R ((S.C D).ζ 3)
  w444202 : ∃ c ≤ R, ∃ n ≤ R, w020244 S D c n
  w265582 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ w398963 U₀ → w943200 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, w123946 R ζ ∧ w134802 S D r₀ c c' ζ) ∧ (w926680.v782114 D → ∃ c, ∃ c' ≤ R, w185776 S D r₀ c c')
def w611689 : Prop := ∀ D U₀ R, w424436.w488272 R D U₀ → w231743 S D U₀ (F R)

def w238320 := w497402 F fun D => w236842 fun h : w209888.w238320 ∧ w926680.v782114 D => h.1 D h.2
def w933428 := w497402 F fun D => w236842 fun h : w209888.w933428 S ∧ w926680.v782114 D => h.1 D h.2
def w621591 := w159674 F (w020585.w453021 S)
def w881677 : Prop := ∀ D R, w224615 D R → w020585.w671489 S D (F R)
def w084010 : Prop := ∀ D R, w224615 D R → H.w790695 (F R) (S.C D)
def w599097 : Prop := ∀ D R, w224615 D R → H.w231743 S D (F R)
end w399838.X
