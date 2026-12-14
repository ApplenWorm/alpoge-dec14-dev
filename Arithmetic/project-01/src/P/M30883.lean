import P.M34725
import P.M74162
import P.M03103

set_option autoImplicit false
noncomputable section
namespace w872523
open w630365 CategoryTheory AlgebraicGeometry MonObj Module Matrix
open w810138.w645496 (w870640)

def w674267 {K : w186652} (χ : v419327 K → w603599) : Prop :=
  ∀ s (N : ℕ+) (ζ : v864631), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev w516666 {K : w186652} {A B : w864268 K} {g g' : ℕ} (Φ : w196953 A g) (Φ' : w196953 B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def w447711 : Prop := v973332 fun {K} _ A _ => ∀ e g (Φ : w196953 A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : w864268 K) (Φ' : w196953 B B.v931964), B.v931964 = A.v931964 → Real e Φ' → v463352 Φ.L Φ'.L ⊤ X) → v995985 Y A
def w229757 : Prop := v973332 fun A B => ∀ g g' (Φ : w196953 A g) (Φ' : w196953 B g') X, w516666 Φ Φ' →
  (w516666 Φ' Φ → w516666 Φ Φ → w254213 Φ.L Φ'.L X → v794786 X A B) ∧ (w739229 X A B → v154270 X A B)
def w216203 : Prop := w397009 → w904720 → w177800 → w104550
def w145926 : Prop := ∀ (K : w186652) [NumberField K], ∃ χ, w674267 χ ∧
  ∀ (A : w864268 K) e g (Φ : w196953 A g), Real e Φ → w704041 χ Φ.L
def w345119 : Prop := v973332 fun {K} _ A _ => ∀ e g (Φ : w196953 A g) χ E (u : _ →+ Additive (A.v294081 (e.comp (algebraMap K _)))),
  Real e Φ → w674267 χ → v601406 χ Φ.L E → w420814 u → ∃ P, v359387 u.ker P Φ.L.j ∧ w674139 u P E
def w971083 : Prop := v973332 fun {K} _ A _ => ∀ e g (Φ : w196953 A g) Δ, Real e Φ → w956790 Φ.L Δ → ∃ k : w870640, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : v419327 K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def w897717 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* v864631) (G : w969949 F) (t : w229600 α (w703009 i G))
  U, w763072 t → Dual t t U → w945875 G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def w562664 : Prop := v973332 fun A _ => ∀ g (Φ : w196953 A g) M X, g = 1 → 0 < M → M ≤ X → w816164 Φ.L M → v167553 Φ.L X → w309814 X A
def w681464 : Prop := ∀ R X m, w299695.w524132 R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ w857491 1 R X) ∧ X * X ^ 4 ≤ w857491 1 R X ∧
  w299695.E 1 R * X * X ≤ w857491 2 R X ∧ w299695.E 1 R * X ≤ w857491 2 R X ∧
    w857491 60 R ((w299695.E 1 R * X * (X * m)) ^ 2) ≤ (w299695.E 1 R * X * X * m + 2) ^ w299695.E 61 R

end w872523
