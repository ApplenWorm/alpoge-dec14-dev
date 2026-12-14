import P.M31363
import P.M76228
import P.M43593
import P.M65533
import P.M58596
import P.M64325

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 w581521.w063846 Matrix MvPolynomial
open w299695 (w981314 w042895)
open w056784 (w992178)

def w224615 (D : w063846) (R : ℕ) : Prop := w524132 R ∧ v721114 D.L R ∧ w436018 ℝ R D.y₀
def w599178 {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, w123946 R (α i j)
def w421579 {n : ℕ} (R : ℕ) (γ : w473129 n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def v080436 (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure w271790 (D D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : w295602 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  w481399 : ad D'.L ℝ z * w343542 α = 0 ∧ D'.w107538 (D'.v804134 z) = ⊥
  mem : ∀ y ∈ D.X, w343542 α *ᵥ y + z ∈ D'.X
def w547025 {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : w063846} (C : D.v410370)
structure w536022 (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, w240050.w053045 M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : w123946 b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def w988602 (c : ℕ) : Prop := ∀ y k η, C.w231743 k y → C.v489348 k y η → ∃ N, D.w632472 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w587303 (c : ℕ) : Prop := ∀ y k N, C.w231743 k y → D.w632472 y N →
  C.v489348 k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : w508236 D.n) (X : ℕ), U ≠ ⊥ ∧
    D.v970510 U y ∧ U ≤ D.v804134 y ∧ D.v699124 U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def w130663 (c : ℕ) : Prop := ∀ y k U X, C.w231743 k y → D.v970510 U y → U ≤ D.v804134 y → U ≠ ⊥ →
  D.v699124 U X → ∃ y₁ k₁, C.w231743 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.v804134 y₁) < Module.finrank ℚ (D.v804134 y) ∧ ∀ N₁, D.w632472 y₁ N₁ → ∃ N, D.w632472 y N ∧ N ≤ (X + N₁ + 2) ^ c
def w260641 (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, w810138.F.w047238 ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.w146679 (D.w245002 p) N
variable (D)
def w583508 (b : ℕ) (y : w295602 D.n ℝ) : Prop := ∃ P, w421579 b P ∧ D.v035323 P (1 / b) y
def w889363 (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, w583508 D b (v089970 γ y)
def w317122 (M b : ℕ) : Prop := D.w499190 M ≤ Subgroup.closure {γ ∈ D.w499190 M | w421579 b γ} ∧
  ∀ γ ∈ D.w499190 1, ∃ t, w421579 b t ∧ t ∈ D.w499190 1 ∧ t⁻¹ * γ ∈ D.w499190 M
def w509102 (a b : ℕ) : Prop := ∀ U y N v, w583508 D a y → D.w496948 U y → D.v547096 U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def w230701 {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (𝔉 : w295602 D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  w981314 D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (w295602 D.n ℝ)) (v : w295602 D.n ℝ → w427199 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ),
      D.w676963 y ∧ w810138.w750543 (w810138.w536605 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w810138.w890648 1 (w810138.w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.w746031 (w t) (y t)
def w830823 {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, 𝔉 (v089970 γ y)) ∧
  (∀ U y N v, 𝔉 y → D.w496948 U y → D.v547096 U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ w230701 D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : w911996)
structure w451509 : Prop where
  nm : ∀ D M R, w224615 D R → v080436 M R → w536022 (S.C D) M (F R)
  w779923 : ∀ D D' α z M M' R, w224615 D R → w224615 D' R → v080436 M R → v080436 M' R → w599178 R α → w436018 ℝ R z → w271790 D D' α z →
    w671894 (F R) (w547025 D.X ((S.C D).θ M) fun y => (S.C D').θ M' (w343542 α *ᵥ y + z))
def w811516 : Prop := ∃ S, w451509 F S
def w279962 : Prop := ∀ n (L : w148367 n) R, w524132 R → v721114 L R → ∀ J ∈ w715738 L, ∃ J' ∈ v202846 L J, w436018 ℝ (F R) J'
def w883958 : Prop := ∀ D R, w224615 D R → w889363 D (F R) ∧ w509102 D R (F R) ∧ ∀ M, 0 < M → M ≤ R → w317122 D M (F R)
def v116446 : Prop := ∀ D R, w224615 D R → w988602 (S.C D) (F R)
def w527224 : Prop := ∀ D R, w224615 D R → w587303 (S.C D) (F R)
def w927362 : Prop := ∀ D R, w224615 D R → w130663 (S.C D) (F R)
def w650551 : Prop := ∀ (D : w063846) (C : D.v410370) b, w524132 b → D.n ≤ b → w123946 b (C.ζ 3) → w988602 C b → w587303 C b → w130663 C b → w260641 C (A 1 b)
def v778588 (n b δ e : ℕ) : ℕ := w731930 (n ^ 2 + 60) (δ + e + b)
def w008321 : Prop := ∀ D R, w224615 D R → w830823 D ((S.C D).θ 3) (F R) (v778588 D.n (F R))
def w549130 : Prop := ∀ (D : w063846) (C : D.v410370), ∃ b, w830823 D (C.θ 3) b (v778588 D.n b)
def w987658 : Prop := ∀ (D : w063846) (C : D.v410370), ∃ b c, (∀ e, Monotone (c · e)) ∧ w830823 D (C.θ 3) b c

def w950676 (D : w063846) {κ : Type} (θ : w295602 D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (w295602 D.n ℝ)) : Prop :=
  {W | w810138.F.w061664 D.X (w810138.F.w357546 θ) D.w060384 V W}.Finite ∧ ({W | w810138.F.w061664 D.X (w810138.F.w357546 θ) D.w060384 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, w810138.F.w061664 D.X (w810138.F.w357546 θ) D.w060384 V W → ∀ c : Fin (w810138.F.dim D.X (w810138.F.w357546 θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ w042895 K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def w176329 : Prop := ∀ (D : w063846) (C : D.v410370) b c, w524132 b → D.n ≤ b → C.r 3 ≤ b → w123946 b (C.ζ 3) → w260641 C b → w830823 D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → v715206 d K → w981314 D.X (C.θ 3) K δ V →
    w950676 D (C.θ 3) K ((w731930 3 b * (c (δ + 1) (w731930 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W → ∃ U y, D.w668408 U y ∧ IsLeast {S | D.w060384 S ∧ W ⊆ S} (w059429 (D.w499190 3) (D.v460018 U y)) ∧
      w234091.w591806 U ((w731930 3 b * (c (δ + 1) (w731930 2 b) + 1) * d) ^ w731930 2 b)
structure w313887 {D : w063846} (C : D.v410370) (M b : ℕ) : Prop where
  w641148 : w524132 b ∧ D.n ≤ b ∧ v080436 M b
  nm : w536022 C 3 b ∧ w536022 C M b
  w779923 : ∀ γ ∈ D.w499190 1, w671894 b (w547025 D.X (C.θ M) fun y => C.θ M (v089970 γ y)) ∧ w671894 b (w547025 D.X (C.θ M) (C.θ 3))
  gen : w317122 D M b
  w040329 : w260641 C b
def w637745 : Prop := ∀ (D : w063846) (C : D.v410370) M b c, w313887 C M b → (∀ e, Monotone (c · e)) → w830823 D (C.θ 3) b c → ∀ J ∈ w715738 D.L, D.y₀ ∈ v202846 D.L J →
  ∃ (r : ℕ) (θ : Fin r → w196953 D.L J → ℂ), ∃ ζ, v827334 D.L J θ M (A 30 b) ζ ∧
    v475981 D.L J θ M ζ (fun δ e => w731930 9 (c (w731930 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def w549953 : Prop := ∀ (D : w063846) M, 0 < M → 3 ∣ M → ∃ (C : D.v410370) (b : ℕ), w313887 C M b
def w568604 : Prop := w549953 → w637745 → (w987658 → v419420) ∧ (w549130 → w363232)
structure v364617 : Prop where
  w779923 : w265480 F ∧ ∀ R, w524132 R → F R ≤ ack 10 R
  nm : w451509 F S
  w253539 : w279962 F
  red : w883958 F
  ar : v116446 F S ∧ w527224 F S ∧ w927362 F S
  w361913 : w008321 F S
def w424917 : Prop := w650551 → w637745 → ∀ F S, v364617 F S → w374723

end w399838
