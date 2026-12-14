import P.M74371

set_option autoImplicit false
noncomputable section
namespace w872523
open Matrix Module
open w810138 (w300491 v460876 w613553 w499241 w040329 w180751 w654877)
open w810138.w645496 (w870640)
open w299695 (w524132)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w023956 : Prop := (∀ x, x ∈ w603599 ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : w603599), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : w603599), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : w603599), a • x = b → a ∣ b) ∧ ∀ x : w603599, (∀ n, IsUnit (x.1 n)) → IsUnit x
def w733392 : Prop := v033979 fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, v795985 (Hom L L' Δ)) ∧ w571054 L L ∧
  (w571054 L L' → w571054 L' L ∧ (∀ L₁ : w911996 Γ ι, w571054 L₁ L → w571054 L₁ L') ∧ ∀ χ, w704041 χ L' → w704041 χ L) ∧
  (∀ (L₁ : w911996 Γ ι) (L₁' : w911996 Γ κ), w571054 L₁ L → w571054 L₁' L' → w571054 (L₁.v078602 L₁') (L.v078602 L')) ∧
  ∀ χ E E', v601406 χ L E → v601406 χ L' E' → v601406 χ (L.v078602 L') (fromBlocks E 0 0 E')
def w615041 : Prop := v033979 fun L L' => (w571054 L L' → w496948 L' L' → w496948 L L) ∧
  (w496948 L L → w496948 L L' → w496948 L' L → w496948 L' L' → w496948 (L.v078602 L') (L.v078602 L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (w496948 L L → w496948 (L.pow μ) (L.pow μ)) ∧ ∀ χ, w704041 χ L → w704041 χ (L.pow μ)
def w243231 : Prop := One fun L => ∀ χ E Δ, v601406 χ L E → v393366 (L.jᵀ * v930430 ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def w664723 : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, w704041 χ L → w496948 L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def w627975 : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : w911996 Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def w369628 : Prop := One fun L => ∀ Δ X, v359527 L Δ X → w614323 L Δ X
def w000681 : Prop := v033979 fun L L' => ∀ χ X, w704041 χ L → w704041 χ L' → w614323 (L.v078602 L') ⊤ X → w434997 L L' X
def w687109 : Prop := One fun L => ∀ χ X, w704041 χ L → w614323 (L.v078602 L) ⊤ X → w841992 L X
def w804198 : Prop := One fun L => ∀ c X, L.j * L.j = -1 → w614323 (L.v078602 (L.w199037 c)) ⊥ X → v261831 L c X
def w456900 : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : w911996 Γ ι, w571054 L₁ L → v463352 L L₁ ⊤ X) → Sub L X
def w721387 : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → w671985 L X

def w411545 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  w654877 (1 / (card ι + 1).factorial) ((v930430 ℝ γ.1)ᵀ * Q * v930430 ℝ γ.1) w
def w780492 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), w524132 R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → w654877 c Q w → v393366 Q U → Proj U N →
    v721114 (w857491 12 R N) (U : Set (Matrix ι ι ℤ))
def w883958 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, w704041 χ L → ∃ (γ : GL ι ℤ) (L₁ : w911996 Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ v601406 χ L₁ E ∧ w654877 (1 / (card ι + 1).factorial) (L₁.jᵀ * v930430 ℝ E) w
def w933428 : Prop := v033979 fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, w524132 R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → v601406 χ L E → v601406 χ L' E' → w654877 c (L.jᵀ * v930430 ℝ E) w → w654877 c (L'.jᵀ * v930430 ℝ E') w' →
    Proj (Hom (L.v078602 L') (L.v078602 L') Δ) N → v721114 (w857491 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def w802107 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), w524132 R → card ι + card κ ≤ R → v721114 X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, w310676 a δ) → ∃ a ∈ U, ∃ δ ≤ w857491 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ w857491 1 R X ∧ |a' j i| ≤ w857491 1 R X
def w007594 : Prop := v033979 fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, w524132 R → card ι + card κ ≤ R → w704041 χ L → w704041 χ L' →
  v359527 (L.v078602 L') Δ X → v463352 L L' Δ (w857491 16 R X)
def w771909 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  w524132 R → card ι ≤ R → Q.PosDef → v393366 Q O.toAddSubgroup → v721114 X (O : Set (Matrix ι ι ℤ)) → Order (w857491 2 R X) O
def w453838 : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, w524132 R → card ι ≤ R → w704041 χ L → v359527 L Δ X → v166931 L Δ (w857491 16 R X)
def w008321 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), w524132 R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | v721114 X (O : Set (Matrix ι ι ℤ)) ∧ v795985 O.toAddSubgroup}.encard ≤ w857491 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | w194980 X x}.encard ≤ w857491 1 R X
def w228005 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), v359387 Λ P j →
  v930430 ℝ γ.1 * j₁ = j * v930430 ℝ γ.1 → v359387 Λ (P * v930430 ℂ γ.1) j₁
def w181703 : Prop := (∀ a b c R X Y, w524132 R → a < c → b < c → X ≤ w857491 b R Y → w857491 a R X ≤ w857491 c R Y) ∧
  (∀ a R X, w524132 R → X ≤ w857491 a R X ∧ w857491 a (w299695.E 1 R) X = w857491 (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ w857491 1 R X ∧ X ^ n ≤ w857491 1 R X ∧ (w299695.E 1 R * X * (w299695.E 1 R * X)) ^ 2 ≤ w857491 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → w857491 99 R d ≤ bound g d

def w906669 : Prop := ∀ h R (k : w870640) (τ : w300491 h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : w810138.w467740 h) (𝔥 : w810138.Lie h), w810138.v354052 (1 / w810138.N.v040221 h) (w810138.v089970 γ.1 τ) ∧ w810138.w645496.w033072 𝔥 (w810138.v089970 γ.1 τ) ∧
    w230523.v721114 (w810138.w645496.v512875 𝔥) (w857491 16 R (finrank ℚ k))
def w243048 : Prop := ∀ h R X (τ : w300491 h) (U : Submodule ℚ (v460876 h ℚ)), w524132 R → 4 * h ≤ R → τ ∈ w499241 h →
  (∀ z ∈ U, w810138.w238469 z ∧ w040329 τ * w810138.toR z = w810138.toR z * w040329 τ) → w230523.v721114 (U : Set (v460876 h ℚ)) (X : ℕ) →
    w230523.v721114 {z | z ∈ U ∧ (w040329 τ * w810138.toR z).trace = 0} (w857491 5 R X)
def w167898 : Prop := ∀ h R X (τ : w300491 h) 𝔥, w524132 R → 4 * h ≤ R → w810138.w645496.w033072 𝔥 τ → w230523.v721114 (w810138.w645496.v512875 𝔥) (X : ℕ) →
  w230523.v721114 (w810138.w645496.v512875 (w810138.v804134 τ)) (w857491 9 R X)
def w191386 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : w300491 h) (j : Matrix ι ι ℝ), w524132 R → 4 * h ≤ R →
  w107230 j τ → τ ∈ w499241 h → (∀ γ : w810138.w467740 h, w107230 j (w810138.v089970 γ.1 τ)) ∧ (Core τ X → ∃ N ≤ w857491 4 R X,
    Proj (Hom (.w708695 j) (.w708695 j) ⊥) N ∧
      Proj (Hom ((w911996.w708695 j).v078602 (.w708695 (-w040329 τ))) ((w911996.w708695 j).v078602 (.w708695 (-w040329 τ))) ⊥) N)
def w689192 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    v930430 ℝ a * j = j' * v930430 ℝ a → ∀ y, y ∈ w431114 j ↔ ∃ x ∈ w431114 j', y = v930430 ℚ a' * x * v930430 ℚ a
def w150023 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : w300491 h) (j : Matrix ι ι ℝ), Sc h R →
  w107230 j τ → Core τ X → w623878 j (w857491 24 R X)

def w030980 : Prop := ∀ (k : w870640) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : w911996 (w409063 k) ι)
  (L' : w911996 (w409063 k) κ), w704268 k L → w704268 k L' → w704268 k (L.v078602 L')
def w014681 : Prop := ∀ (k : w870640) (ι : Type) [Fintype ι] [DecidableEq ι] (L : w911996 (w409063 k) ι) c, w357444 c → w704268 k L →
  w704268 k (L.w199037 c)
def w480319 : Prop := ∀ (k : w870640) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : w911996 (w409063 k) ι),
  (∀ L' : w911996 (w409063 k) κ, w571054 L' L → w704268 k L → w704268 k L') ∧ (w704268 k L → w704268 k (L.pow κ))
def w355281 : Prop := ∀ (k : w870640) (ι : Type) [Fintype ι] [DecidableEq ι] (L : w911996 (w409063 k) ι), w704268 k L →
  ∃ τ : w300491 (4 * card ι), Over k τ ∧ w107230 L.j τ
def w663842 : Prop := ∀ k₁ k₂ : w870640, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : w870640, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : w409063 k →* w409063 k, w357444 c

def w836032 : Prop := v033979 fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : w870640) (r : w409063 k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → w357444 c → w767388 k r χ L → w767388 k r χ L' →
    w496948 L L' → w496948 L' L → v296077 L L' r c (w857491 60 R (finrank ℚ k))

end w872523
