import P.M21270
import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523
open w630365 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open w810138 (w613553)
open w810138.w645496 (w870640)
open Fintype (card)

abbrev w969949 (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev w703009 {F : Type} [Field F] (i : F →+* v864631) (G : w969949 F) : Type := CategoryTheory.Over.mk (w756521 i) ⟶ G.X
abbrev w229600 (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev v419327 (K : w186652) : Type := v864631 ≃ₐ[K] v864631
def w763072 {α C : Type} [Group C] (t : w229600 α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* v864631} {G H : w969949 F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : w229600 α (w703009 i G)) (t' : w229600 κ (w703009 i H))
def w892880 (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (v930430 (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, w892880 t t' f a ∧ ∀ δ, w310676 a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, w892880 t t' f a
  ext : ∀ f f' a, w892880 t t' f a → w892880 t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : w186652}
structure w196953 (A : w864268 K) (g : ℕ) where
  L : w911996 (v419327 K) (w613553 g)
  t : w229600 (w613553 g) (w207321 A)
  w560527 : w763072 t
  law : ∀ s n p, v089970 s (t n (ofAdd p)) = t n (ofAdd (w293067 n (L.ρ s) *ᵥ p))
variable {A : w864268 K} {g : ℕ}
def w907039 (u : w207321 A ≃* w703009 (RingHom.id _) (w199037 A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def w196953.up (Φ : w196953 A g) (u : w207321 A ≃* w703009 (RingHom.id _) (w199037 A)) : w229600 (w613553 g) (w703009 (RingHom.id _) (w199037 A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def v949032 (e : v864631 →+* ℂ) {k : w870640} (r : w409063 k →* v419327 K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def v973332 (P : ∀ {K : w186652} [NumberField K], w864268 K → w864268 K → Prop) : Prop :=
  ∀ (K : w186652) [NumberField K] (A B : w864268 K), P A B

def w335341 : Prop := v973332 fun A _ => ∃ u, w907039 (A := A) u
def w411425 : Prop := ∀ (K : w186652) (e : v864631 →+* ℂ) (k : w870640), (∀ x : K, e x ∈ k) → ∃ r : w409063 k →* v419327 K, v949032 e r
def w707379 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* v864631) (G : w969949 F) (t : w229600 α (w703009 i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), w763072 t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → w945875 G O
def w973064 : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* v864631)
  (G H : w969949 F) (t : w229600 α (w703009 i G)) (t' : w229600 κ (w703009 i H)) U X Y, w763072 t → w763072 t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, w310676 a δ) → ∃ a ∈ U, ∃ δ ≤ X, w310676 a δ) → w623087 i G H Y
def w112912 : Prop := v973332 fun A B => ∀ g g' (Φ : w196953 A g) (Φ' : w196953 B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → w434997 Φ.L Φ'.L X → w739229 X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → w671985 Φ.L X → v693855 X A)
def w790012 : Prop := v973332 fun A _ => ∀ g (Φ : w196953 A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → w841992 Φ.L X → w434145 X A
def w613787 : Prop := v973332 fun {K} _ A _ => ∀ e g (Φ : w196953 A g) (k : w870640) (r : w409063 k →* v419327 K) c X Y, v949032 e r → w357444 c →
  X ^ card (w613553 g) ≤ Y → v261831 (Φ.L.v663963 r) c X → w490614 Y A
def w518261 : Prop := v973332 fun A _ => ∀ (_ : w196953 A A.v931964) X, w490614 X A → w580666 X A

end w872523
