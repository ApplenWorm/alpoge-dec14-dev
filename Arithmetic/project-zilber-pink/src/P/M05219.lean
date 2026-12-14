import P.M99013
import P.M58596
import P.M26483
import P.M20087

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter
open w810138 (w300491 w143928 w478944 w890648 w536605)
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852 w903345)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w830832 {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) (k : w870640) (ξ : Fin (C.r 3) × Fin (C.r 3) → k) : Prop :=
  C.w231743 k y ∧ ∀ i, (ξ i : ℂ) = w022064 (C.θ 3 y) i
def w360744 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : w870640) [NumberField k] ξ, w830832 (S.C D) y k ξ →
  (S.C D).w231743 k y' → H.v721114 D y (A ^ c) ∨ w654877 k (fun O => H.w839332 (S.C D) y O ∨
    (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y')) O ∧ y' ∉ w059429 (D.w499190 3) {y})) (ht ξ / A + A ^ c)
def w999093 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℝ, ∀ y (k : w870640) [NumberField k] ξ (t : ℝ), w830832 (S.C D) y k ξ →
  w654877 k (H.w839332 (S.C D) y) t → ht ξ ≤ c * (w909225 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def w970778 : Prop := ∃ c : ℝ, ∀ (K k : w870640) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = w228282.w642562.w773707 K ξ \ {ξ} →
  (∀ w005195 ∈ T, ∀ (k' : w870640) [NumberField k'], k ≤ k' → (∀ i, w005195 i ∈ k') → w654877 k' (w337852 ξ w005195) (lam w005195)) →
    w909225 k ≤ w909225 K + c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ w005195 ∈ T, lam w005195
def w219439 (D : w063846) (X : ℝ) (y y' : w295602 D.n ℝ) : Prop :=
  ∃ (U : w508236 D.n) (N : ℕ), D.v970510 U y ∧ U ≤ D.v804134 y ∧ D.v699124 U N ∧ (N : ℝ) ≤ X ∧ y' ∈ w059429 (D.w499190 3) (D.v460018 U y)
def w483112 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : w870640) [NumberField k₀] [NumberField k],
  (S.C D).w231743 k₀ y → k₀ ≤ k → (S.C D).w231743 k y' → w219439 D (A ^ c) y y' ∨
    w654877 k (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y'))) (w909225 k₀ / A + (A + Module.finrank ℚ k) ^ c)
def w954703 : Prop := w883958 → w112019 → w573373 → w234091.v132643 → w234091.K → w234091.w453409 → w234091.v999912 → w234091.w074002 → w234091.w561525 → w234091.w276988 → w234091.v206540 → w234091.w481345 → w234091.w706953 →
  w970778 → ∀ S, w360744 S → w999093 S → w483112 S

structure w892357 (g : ℕ) where
  (D w878712 E : w063846)
  ρ : w295602 w878712.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ
  π : w300491 g → w295602 w878712.n ℝ
  e : Fin w878712.n ⊕ Fin D.n ≃ Fin E.n
  w979631 : w234091.w568521 w878712 ρ π
  w938532 : w234091.w028215 e
namespace w892357
variable {g r M : ℕ} {𝔲 : w228282.Sub r} (B : w892357 g)
abbrev P (r : ℕ) := w300491 (g + r) × w295602 B.D.n ℝ
def X (r : ℕ) : Set (B.P r) := w228282.w982834 g r ×ˢ B.D.X
def v687841 (x : B.P r) : w295602 B.E.n ℝ := w234091.v780494 B.e (B.π (w228282.v918804 x.1)) x.2
abbrev L (r : ℕ) := w810138.Lie (g + r) × w508236 B.E.n
variable {B}
def v460018 (l : B.L r) (x : B.P r) : Set (B.P r) := {z | z.1 ∈ w228282.v460018 l.1 x.1 ∧ B.v687841 z ∈ B.E.v460018 l.2 (B.v687841 x)}
def w496948 (l : B.L r) (x : B.P r) : Prop := w228282.w496948 l.1 x.1 ∧ B.E.w496948 l.2 (B.v687841 x)
def w668408 (l : B.L r) (x : B.P r) : Prop := w228282.w668408 l.1 x.1 ∧ B.E.w668408 l.2 (B.v687841 x)
def w117227 (l : B.L r) (N : ℕ) : Prop := w228282.w117227 l.1 N ∧ ∃ N' ≤ N, B.E.v699124 l.2 N'
def w457948 (l : B.L r) (x : B.P r) : ℕ := w228282.w457948 (l.1 ⊓ LieSubalgebra.lieSpan ℚ _ {A | w228282.w155687 A ∧ w228282.w769232 A = 0}) x.1 +
  B.E.w457948 (l.2 ⊓ Submodule.span ℚ {a | ∃ A ∈ l.1, w228282.w769232 A = B.ρ fun i => a (B.e (.inl i))}) (B.v687841 x)
def w240665 (𝔲 : w228282.Sub r) (x : B.P r) : B.L r := (w228282.w240665 𝔲 x.1, B.E.v804134 (B.v687841 x))
def w059429 (M : ℕ) (W : Set (B.P r)) : Set (B.P r) :=
  {z | ∃ γ ∈ w228282.w457624 g r M, ∃ δ ∈ B.D.w499190 M, ∃ x ∈ W, z = (w810138.v089970 γ.1 x.1, v089970 δ x.2)}
def w228768 {κ κ' : Type} (θ : w300491 (g + r) → κ → ℂ) (θ' : w295602 B.D.n ℝ → κ' → ℂ) (x : B.P r) (i : κ × κ') : ℂ := θ x.1 i.1 * θ' x.2 i.2
def w060384 (M : ℕ) (𝔲 : w228282.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, w668408 l x ∧ w228282.v482476 g 𝔲 ≤ l.1 ∧ S = w059429 M (v460018 l x)
def w930344 (M : ℕ) (𝔲 : w228282.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, w496948 l x ∧ w228282.v482476 g 𝔲 ≤ l.1 ∧ S = w059429 M (v460018 l x)
def v657442 (M : ℕ) (𝔲 : w228282.Sub r) (x : B.P r) : Set (B.P r) := w059429 M (v460018 (w240665 𝔲 x) x)
def w632472 (M : ℕ) (S : Set (B.P r)) (N : ℕ) : Prop := ∃ l x, w668408 l x ∧ w117227 l N ∧ S = w059429 M (v460018 l x)
def w676963 (x : ℂ → B.P r) : Prop := w228282.w481202 (fun t => (x t).1) ∧ w810138.w750543 (fun t => B.D.co B.D.y₀ (x t).2) ∧
  (∀ t ∈ Metric.ball (0 : ℂ) 1, (x t).2 ∈ B.D.X) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, x t ≠ x 0
end w892357
open w892357
def w292993 (Q : ∀ (g r _M : ℕ) (_ : w228282.Sub r) (B : w892357 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  w228282.w820043 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (w228768 𝒟.θ θ)
def w981113 (S : w911996) (Q : ∀ (g r _M : ℕ) (_ : w228282.Sub r) (B : w892357 g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  w228282.w820043 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : w892357 g, Q g r M 𝔲 B _ (w228768 𝒟.θ ((S.C B.D).θ M))
def w282578 : Prop := w292993 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, w810138.F.v827334 (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (θ x) (θ z) ↔ z ∈ w059429 M (v460018 (w228282.v482476 _ 𝔲, ⊥) x)
def w809032 : Prop := w292993 fun g r M 𝔲 B _ _ θ => ∀ l x, w496948 l x → w228282.v482476 g 𝔲 ≤ l.1 →
  w810138.F.w989219 (B.X r) (w810138.F.w357546 θ) (w059429 M (v460018 l x)) ∧
    w810138.F.dim (B.X r) (w810138.F.w357546 θ) (w059429 M (v460018 l x)) + Module.finrank ℚ 𝔲 = w457948 l x
def w925510 : Prop := ∀ g, w143928 fun M => 3 ∣ M → ∀ r (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, w676963 x → (∀ t ∈ Metric.ball (0 : ℂ) 1, w228768 (w228282.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, w496948 l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) ∧ ∀ a b,
    w890648 a (fun t => Sum.elim (w536605 (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    w890648 b (fun t => w810138.F.v343061 (w228768 (w228282.co M) θ) c₀ (x t)) → w457948 l (x 0) + 1 ≤ a + b
def w142869 : Prop := w292993 fun g r M 𝔲 B _ _ θ => ∀ V, w810138.F.w989219 (B.X r) (w810138.F.w357546 θ) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, w810138.F.w061664 (B.X r) (w810138.F.w357546 θ) (w930344 M 𝔲) V W → ∃ l ∈ 𝒰, ∃ x, w496948 l x ∧ w228282.v482476 g 𝔲 ≤ l.1 ∧
    IsLeast {Z | w930344 M 𝔲 Z ∧ W ⊆ Z} (w059429 M (v460018 l x))
def w663183 : Prop := w292993 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), w810138.F.v556251 (B.X r) (w810138.F.w357546 θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ w810138.F.dim (B.X r) (w810138.F.w357546 θ) (v657442 M 𝔲 p) = k ∧ w228282.w642562.w775760 𝔲 N s.1 p.1 ∧ w219439 B.E N (B.v687841 p) (B.v687841 s)) →
    (∀ p ∈ F, ∀ q ∈ F, w478944 (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V p
def w054491 : Prop := w292993 fun _ r M 𝔲 B _ _ θ => w810138.F.v347552 (B.X r) θ (v657442 M 𝔲) (w632472 M)
def w238545 (S : w911996) : Prop := w981113 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ w810138.F.Spec (B.X r) θ (w060384 M 𝔲) (v657442 M 𝔲) (w632472 M) ζ
def w653445 (S : w911996) : Prop := w981113 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  w810138.F.v556251 (B.X r) (w810138.F.w704162 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, w810138.F.w047238 K d (θ p) →
    ¬ w810138.F.v383889 (B.X r) θ (v657442 M 𝔲) V p → w632472 M (v657442 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      w810138.F.v089376 (B.X r) θ σ p p' ∧ (w903345 𝔲 c p'.1 ∨ H.v721114 B.D p'.2 c)
def w200147 (S : w911996) : Prop := w981113 S fun _ r M 𝔲 B _ _ θ => w810138.F.w485932 (B.X r) (w810138.F.w357546 θ) (w060384 M 𝔲)
def w458981 : Prop := w282578 → w809032 → w142869 → w054491 → ∀ S, w238545 S → w653445 S → w200147 S
def w305958 : Prop := w282578 → w809032 → (∃ S, w200147 S) → w789668
def w233868 : Prop := (∃ S, v116446 S) → w789668
end w175273
